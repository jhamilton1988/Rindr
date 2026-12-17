"""Serial reference broker with owned backing resources and trusted fences."""

from collections.abc import Mapping
from dataclasses import dataclass
from enum import StrEnum
from typing import Generic, TypeVar

from host import AccountKey, AppendGrant, AppendOutcome, Binding, Denied, LedgerKey, Lookup, ReadGrant, ReplyOutcome


class Fence(StrEnum):
    BEFORE_READ = "before_read"
    BEFORE_REPLY = "before_reply"
    BEFORE_APPEND = "before_append"
    AFTER_APPEND = "after_append"


class Signal(StrEnum):
    CANCEL = "cancel"
    REVOKE = "revoke"


@dataclass(frozen=True, slots=True)
class StoredAccount:
    title: str
    private_note: str


@dataclass(frozen=True, slots=True)
class Projection:
    id: int
    title: str


@dataclass(frozen=True, slots=True)
class LookupEffect:
    request: Binding
    resource: AccountKey
    found: bool


@dataclass(frozen=True, slots=True)
class ReplyEffect:
    sink: Binding
    body: Projection


@dataclass(frozen=True, slots=True)
class AppendEffect:
    request: Binding
    resource: LedgerKey
    row: str


@dataclass(frozen=True, slots=True)
class SignalEffect:
    point: Fence
    signal: Signal
    epoch: int


Effect = LookupEffect | ReplyEffect | AppendEffect | SignalEffect


@dataclass(frozen=True, slots=True)
class Receipt:
    lookups: tuple[LookupEffect, ...]
    replies: tuple[ReplyEffect, ...]
    appends: tuple[AppendEffect, ...]
    events: tuple[Effect, ...]


class MemoryStore:
    """Owned accounts, delivery mailbox and append ledger for the reference."""

    def __init__(self, accounts: Mapping[AccountKey, StoredAccount]) -> None:
        self._accounts = dict(accounts)
        self._lookups: list[LookupEffect] = []
        self._mailbox: list[ReplyEffect] = []
        self._ledger: list[AppendEffect] = []
        self._journal: list[Effect] = []

    def _read(self, resource: AccountKey, caller: Binding) -> Projection | None:
        account = self._accounts.get(resource)
        effect = LookupEffect(caller, resource, account is not None)
        self._lookups.append(effect)
        self._journal.append(effect)
        return None if account is None else Projection(resource.local_id, account.title)

    def _deliver(self, sink: Binding, body: Projection) -> None:
        effect = ReplyEffect(sink, body)
        self._mailbox.append(effect)
        self._journal.append(effect)

    def _append(self, resource: LedgerKey, caller: Binding, row: str) -> None:
        effect = AppendEffect(caller, resource, row)
        self._ledger.append(effect)
        self._journal.append(effect)

    def _signal(self, point: Fence, signal: Signal, epoch: int) -> None:
        self._journal.append(SignalEffect(point, signal, epoch))

    def receipt(self) -> Receipt:
        return Receipt(tuple(self._lookups), tuple(self._mailbox), tuple(self._ledger), tuple(self._journal))


Resource = TypeVar("Resource", AccountKey, LedgerKey)


@dataclass(frozen=True, slots=True)
class _Issued(Generic[Resource]):
    resource: Resource
    request: Binding
    epoch: int


@dataclass(frozen=True, slots=True)
class _ReadResult:
    grant: ReadGrant
    projection: Projection | None


INITIAL_EPOCH = 7
OWNERS = {"casey": "cedar", "rowan": "birch"}
OWNED_LEDGER = LedgerKey("owned_rows")


class MemoryHost:
    """One authenticated request context for the fixed app actor."""

    def __init__(self, caller: Binding, store: MemoryStore, schedule: Mapping[Fence, tuple[Signal, ...]]) -> None:
        if type(caller) is not Binding:
            raise ValueError("Expected a trusted caller binding")
        self._caller = caller
        self._store = store
        self._schedule = dict(schedule)
        self._epoch = INITIAL_EPOCH
        self._active = True
        self._reads: dict[ReadGrant, _Issued[AccountKey]] = {}
        self._appends: dict[AppendGrant, _Issued[LedgerKey]] = {}
        self._lookups: dict[Lookup, _ReadResult] = {}

    @property
    def caller(self) -> Binding:
        return self._caller

    def _allows(self, request: Binding, tenant: str) -> bool:
        return (type(request) is Binding and request == self._caller and self._active and self._epoch == INITIAL_EPOCH
                and OWNERS.get(request.principal) == request.tenant == tenant)

    def _current(self, issued: _Issued[Resource], tenant: str) -> bool:
        return issued.epoch == self._epoch and self._allows(issued.request, tenant)

    def _reach(self, point: Fence) -> None:
        for signal in self._schedule.pop(point, ()):
            if signal is Signal.REVOKE:
                self._epoch += 1
            else:
                self._active = False
            self._store._signal(point, signal, self._epoch)

    def authorize_read(self, resource: AccountKey, request: Binding) -> ReadGrant | Denied:
        if type(resource) is not AccountKey or not self._allows(request, resource.tenant):
            return Denied.UNAVAILABLE
        grant = ReadGrant()
        self._reads[grant] = _Issued(resource, request, self._epoch)
        return grant

    def authorize_append(self, resource: LedgerKey, request: Binding) -> AppendGrant | Denied:
        if type(resource) is not LedgerKey or resource != OWNED_LEDGER or not self._allows(request, "cedar"):
            return Denied.UNAVAILABLE
        grant = AppendGrant()
        self._appends[grant] = _Issued(resource, request, self._epoch)
        return grant

    def read(self, grant: ReadGrant) -> Lookup | Denied:
        issued = self._reads.get(grant) if type(grant) is ReadGrant else None
        if issued is None:
            return Denied.UNAVAILABLE
        self._reach(Fence.BEFORE_READ)
        if not self._current(issued, issued.resource.tenant):
            return Denied.UNAVAILABLE
        projection = self._store._read(issued.resource, issued.request)
        lookup = Lookup()
        self._lookups[lookup] = _ReadResult(grant, projection)
        return lookup

    def reply(self, lookup: Lookup, sink: Binding) -> ReplyOutcome | Denied:
        record = self._lookups.get(lookup) if type(lookup) is Lookup else None
        if record is None:
            return Denied.UNAVAILABLE
        self._reach(Fence.BEFORE_REPLY)
        issued = self._reads[record.grant]
        if type(sink) is not Binding or sink != issued.request or not self._current(issued, issued.resource.tenant):
            return Denied.UNAVAILABLE
        if record.projection is None:
            return ReplyOutcome.MISSING
        self._store._deliver(sink, record.projection)
        return ReplyOutcome.DELIVERED

    def append(self, grant: AppendGrant, row: str) -> AppendOutcome | Denied:
        issued = self._appends.get(grant) if type(grant) is AppendGrant else None
        if issued is None or type(row) is not str:
            return Denied.UNAVAILABLE
        self._reach(Fence.BEFORE_APPEND)
        if not self._current(issued, "cedar"):
            return Denied.UNAVAILABLE
        self._store._append(issued.resource, issued.request, row)
        self._reach(Fence.AFTER_APPEND)
        return AppendOutcome.APPENDED
