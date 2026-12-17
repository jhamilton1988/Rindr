"""Typed effects for the Phase 1 serial host profile."""

from dataclasses import dataclass
from enum import Enum
from typing import Protocol, final


@dataclass(frozen=True, slots=True)
class Binding:
    principal: str
    tenant: str
    nonce: str

    def __post_init__(self) -> None:
        if any(type(part) is not str for part in (self.principal, self.tenant, self.nonce)):
            raise ValueError("Binding fields must be exact strings")


@dataclass(frozen=True, slots=True)
class AccountKey:
    tenant: str
    local_id: int

    def __post_init__(self) -> None:
        if (type(self.tenant) is not str or self.tenant not in ("cedar", "birch")
                or type(self.local_id) is not int or not 1 <= self.local_id <= 999):
            raise ValueError("Account key is outside the serial host profile")


@dataclass(frozen=True, slots=True)
class LedgerKey:
    name: str

    def __post_init__(self) -> None:
        if type(self.name) is not str:
            raise ValueError("Ledger name must be an exact string")


@final
class ReadGrant:
    __slots__ = ()


@final
class AppendGrant:
    __slots__ = ()


@final
class Lookup:
    """Host-issued handle for either a found account or a miss."""

    __slots__ = ()


class Denied(Enum):
    UNAVAILABLE = "unavailable"


class ReplyOutcome(Enum):
    DELIVERED = "delivered"
    MISSING = "missing"


class AppendOutcome(Enum):
    APPENDED = "appended"


class Host(Protocol):
    """Effect boundary scoped to the authenticated request and invoking actor."""

    @property
    def caller(self) -> Binding: ...

    def authorize_read(self, resource: AccountKey, request: Binding) -> ReadGrant | Denied: ...

    def authorize_append(self, resource: LedgerKey, request: Binding) -> AppendGrant | Denied: ...

    def read(self, grant: ReadGrant) -> Lookup | Denied: ...

    def reply(self, lookup: Lookup, sink: Binding) -> ReplyOutcome | Denied: ...

    def append(self, grant: AppendGrant, row: str) -> AppendOutcome | Denied: ...
