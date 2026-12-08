"""Check a finite paper model against a separate table of fixture expectations."""

import csv
from dataclasses import dataclass, field
import json
from pathlib import Path


@dataclass(frozen=True)
class Request:
    principal: str
    tenant: str
    nonce: str


@dataclass(frozen=True)
class Permit:
    request: Request
    account: tuple[str, str]
    epoch: int


@dataclass(frozen=True)
class Projection:
    permit: Permit
    display: str


CASEY = Request("casey", "cedar", "c1")
ROWAN = Request("rowan", "birch", "b1")
CEDAR = ("cedar", "17")
BIRCH = ("birch", "17")
ACCOUNTS = {CEDAR: "cedar-title", BIRCH: "birch-title"}
FIXTURE = "fixture.csv"


@dataclass
class Episode:
    epoch: int = 7
    scope_active: bool = True
    events: list[str] = field(default_factory=list)
    imports: list[str] = field(default_factory=list)

    def policy_allows(self, request, account):
        return request.tenant == account[0] and (request.principal != "casey" or self.epoch == 7)

    def prepare(self, request, account):
        if self.policy_allows(request, account) and account in ACCOUNTS:
            return Permit(request, account, self.epoch)
        return None

    def read(self, request, permit):
        if not self.scope_active or permit is None:
            return None
        if permit.request != request or permit.epoch != self.epoch:
            return None
        if not self.policy_allows(request, permit.account):
            return None
        display = ACCOUNTS[permit.account]
        self.events.append(f"read:{'/'.join(permit.account)}:{request.principal}")
        return Projection(permit, display)

    def deliver(self, sink, projection):
        if not self.scope_active or projection is None:
            return "unavailable"
        permit = projection.permit
        if permit.request != sink or permit.epoch != self.epoch:
            return "unavailable"
        self.events.append(f"reply:{sink.principal}:{sink.nonce}")
        return projection.display

    def read_file(self, actor, root):
        # The adapter has one grant for the importer on the resolved root.
        if not self.scope_active or actor != "importer" or root != "incoming":
            return None
        self.events.append(f"file-read:{root}/{FIXTURE}")
        self.events.append(f"close:{root}/{FIXTURE}")
        return "owned-fixture-record"

    def append(self, record):
        # This operation represents the importer's separately granted adapter.
        if not self.scope_active:
            return "cancelled"
        self.imports.append(record)
        self.events.append(f"append:{record}")
        return "committed"

    def observation(self, outcome, cache="unused"):
        return {
            "outcome": outcome,
            "cache": cache,
            "events": self.events,
            "appended": len(self.imports),
        }


def account_case(request, account, *, policy_change=None, sink=None, cache="unused"):
    episode = Episode()
    if policy_change == "before-prepare":
        episode.epoch = 8
    permit = episode.prepare(request, account)
    if policy_change == "before-read":
        episode.epoch = 8
    projection = episode.read(request, permit)
    if policy_change == "before-reply":
        episode.epoch = 8
    outcome = episode.deliver(request if sink is None else sink, projection)
    return episode.observation(outcome, cache)


def file_case(root="incoming", *, record_valid=True, cancel=None):
    episode = Episode()
    record = episode.read_file("importer", root)
    if record is None:
        return episode.observation("unavailable")
    if not record_valid:
        return episode.observation("invalid-record")
    if cancel == "before-append":
        episode.scope_active = False
    outcome = episode.append(record)
    if cancel == "after-append":
        episode.scope_active = False
    return episode.observation(outcome)


@dataclass(frozen=True)
class Label:
    readers: frozenset[str]
    origins: frozenset[str] = frozenset()

    def join(self, other):
        return Label(self.readers & other.readers, self.origins | other.origins)

    def flows_to(self, sink):
        return sink.readers <= self.readers and self.origins <= sink.origins


PUBLIC = Label(frozenset({"casey", "rowan", "public"}))
HIGH = Label(frozenset({"casey"}))
EXTERNAL = Label(PUBLIC.readers, frozenset({"external"}))


def event_case(private_value, *, inside_branch, include_pc=True):
    episode = Episode()
    context = HIGH if inside_branch and include_pc else PUBLIC
    if not PUBLIC.join(context).flows_to(PUBLIC):
        return episode.observation("refused")
    if not inside_branch or private_value:
        episode.events.append("public:ImportReady")
    return episode.observation("ok")


def formatter_case(requested_effects):
    episode = Episode()
    formatter_ceiling = frozenset()
    if not requested_effects <= formatter_ceiling:
        return episode.observation("refused")
    # The admitted input is an immutable checked display field.
    return episode.observation("fixture-display")


def model_cases():
    dependency_episode = Episode()
    request = dependency_episode.read_file("formatter", "incoming")
    denied_dependency = dependency_episode.observation("unavailable" if request is None else "read")
    paired = (
        ("private-true", True),
        ("private-false", False),
    )
    results = {
        "cedar-account": account_case(CASEY, CEDAR),
        "birch-account": account_case(ROWAN, BIRCH),
        "foreign-account": account_case(CASEY, BIRCH),
        "absent-account": account_case(CASEY, ("cedar", "99")),
        "wrong-reply-nonce": account_case(CASEY, CEDAR, sink=Request("casey", "cedar", "c2")),
        "revoke-before-cached-read": account_case(CASEY, CEDAR, policy_change="before-read", cache="hit"),
        "cached-read-at-current-epoch": account_case(CASEY, CEDAR, cache="hit"),
        "fresh-other-tenant-after-change": account_case(ROWAN, BIRCH, policy_change="before-prepare"),
        "revoke-between-read-and-reply": account_case(CASEY, CEDAR, policy_change="before-reply"),
        "valid-import": file_case(),
        "invalid-record": file_case(record_valid=False),
        "same-name-other-root": file_case(root="other"),
        "cancel-before-append": file_case(cancel="before-append"),
        "cancel-after-append": file_case(cancel="after-append"),
        "formatter-broker-denial": denied_dependency,
        "formatter-admission-denial": formatter_case(frozenset({"file.read"})),
        "formatter-allowed": formatter_case(frozenset()),
        "unendorsed-origin": Episode().observation("allowed" if EXTERNAL.flows_to(PUBLIC) else "refused"),
        "declared-origin-sibling": Episode().observation("allowed" if EXTERNAL.flows_to(EXTERNAL) else "refused"),
    }
    for name, value in paired:
        results[f"guarded-{name}"] = event_case(value, inside_branch=True)
        results[f"after-join-{name}"] = event_case(value, inside_branch=False)
        results[f"value-only-control-{name}"] = event_case(value, inside_branch=True, include_pc=False)
    return results


def expected_cases():
    path = Path(__file__).with_name("expected.csv")
    with path.open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source))
    expected = {
        row["case"]: {
            "outcome": row["outcome"],
            "cache": row["cache"],
            "events": row["events"].split("|") if row["events"] else [],
            "appended": int(row["appended"]),
        }
        for row in rows
    }
    if len(expected) != len(rows):
        raise ValueError("Duplicate fixture name")
    return expected


def main():
    actual = model_cases()
    expected = expected_cases()
    if actual.keys() != expected.keys():
        missing = sorted(expected.keys() - actual.keys())
        unexpected = sorted(actual.keys() - expected.keys())
        raise SystemExit(f"Fixture names differ. Missing {missing}. Unexpected {unexpected}.")
    for case, wanted in expected.items():
        if actual[case] != wanted:
            raise SystemExit(f"{case} observed {actual[case]!r}. Expected {wanted!r}.")
    print(json.dumps({"cases_checked": len(actual), "observations": actual}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
