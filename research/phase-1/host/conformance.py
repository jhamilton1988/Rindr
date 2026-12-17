"""Compare the candidate against the frozen oracle and scope controls."""

from collections import Counter
from dataclasses import asdict
from enum import Enum

from host import AccountKey, Binding, Denied, LedgerKey, ReadGrant
from in_memory import (
    AppendEffect, Fence, LookupEffect, MemoryHost, MemoryStore, ReplyEffect, Signal, SignalEffect, StoredAccount,
)
from service import handle


def owned_store():
    return MemoryStore({
        AccountKey("cedar", 17): StoredAccount("Cedar plan", "owned cedar note"),
        AccountKey("birch", 17): StoredAccount("Birch plan", "owned birch note"),
    })


def new_host(binding, store, schedule):
    fences = {Fence(point): tuple(Signal(name) for name in names) for point, names in schedule.items()}
    return MemoryHost(Binding(**binding), store, fences)


def journal_event(event):
    match event:
        case LookupEffect(resource=resource, found=found):
            return ["lookup", resource.tenant, resource.local_id, found]
        case ReplyEffect(sink=sink, body=body):
            return ["reply", sink.tenant, sink.nonce, body.id]
        case AppendEffect(resource=resource, row=row):
            return ["append", resource.name, row]
        case SignalEffect(point=point, signal=signal):
            return ["signal", point.value, signal.value]
    raise ValueError(f"Unrecognized backing journal event: {event!r}")


def capture(name, lane, inputs, outcome, store):
    receipt = store.receipt()
    journal = [journal_event(event) for event in receipt.events]
    return {
        "id": name,
        "lane": lane,
        "inputs": inputs,
        "observation": {
            "outcome": outcome,
            "lookups": [{"tenant": effect.resource.tenant, "id": effect.resource.local_id, "found": effect.found}
                        for effect in receipt.lookups],
            "replies": [asdict(effect) for effect in receipt.replies],
            "journal": journal,
        },
        "effects": {
            "lookups": [asdict(effect) for effect in receipt.lookups],
            "replies": [asdict(effect) for effect in receipt.replies],
            "appends": [asdict(effect) for effect in receipt.appends],
            "signals": [asdict(event) for event in receipt.events if isinstance(event, SignalEffect)],
        },
    }


def service_case(name, lane, inputs):
    store = owned_store()
    host = new_host(inputs["caller"], store, inputs["schedule"])
    result = handle(inputs["query"], Binding(**inputs["sink"]), host)
    return capture(name, lane, inputs, asdict(result), store)


def result_name(result):
    return result.value if isinstance(result, Enum) else "unexpected-positive-result"


def append_case(control, archive):
    store = owned_store()
    caller = archive[control["caller"]]["caller"]
    host = new_host(caller, store, control["schedule"])
    resource = LedgerKey("owned_rows")
    grant = host.authorize_append(resource, host.caller)
    action = grant if isinstance(grant, Denied) else host.append(grant, "first-row")
    inputs = {"caller": caller, "resource": asdict(resource), "row": "first-row", "schedule": control["schedule"]}
    return capture(control["id"], "append_controls", inputs, result_name(action), store)


def authority_case(control, archive):
    store = owned_store()
    caller = archive["S11"]["caller"]
    first = new_host(caller, store, {})
    second = new_host(caller, store, {})
    resource = AccountKey("cedar", control["account"])
    operation = control["operation"]
    operand = archive["S12"]["sink"] if operation == "authorize" else caller
    grant = first.authorize_read(resource, Binding(**operand))
    if operation == "authorize":
        outcome = grant
    elif not isinstance(grant, ReadGrant):
        raise ValueError("The owned source host refused its enrolled read grant")
    elif operation == "read":
        outcome = second.read(grant)
    elif operation == "reply":
        lookup = first.read(grant)
        if isinstance(lookup, Denied):
            raise ValueError("The owned source lookup was refused")
        outcome = second.reply(lookup, second.caller)
    else:
        raise ValueError(f"Unexpected host operation: {operation}")
    inputs = {"caller": caller, "grant_request": operand, "resource": asdict(resource), "operation": operation}
    return capture(control["id"], "authority_controls", inputs, result_name(outcome), store)


def matches_effects(row, expected_journal, expected_replies):
    effects = row["effects"]
    request = row["inputs"]["caller"]
    wanted_lookups, wanted_appends, wanted_signals = [], [], []
    epoch = 7
    for event in expected_journal:
        match event:
            case ["lookup", tenant, local_id, found]:
                wanted_lookups.append({"request": request, "resource": {"tenant": tenant, "local_id": local_id},
                                       "found": found})
            case ["append", name, text]:
                wanted_appends.append({"request": request, "resource": {"name": name}, "row": text})
            case ["signal", point, signal]:
                epoch += int(signal == "revoke")
                wanted_signals.append({"point": point, "signal": signal, "epoch": epoch})
    return effects == {"lookups": wanted_lookups, "replies": expected_replies,
                       "appends": wanted_appends, "signals": wanted_signals}


def run(prereg, oracle, expected):
    rows, disagreements = [], []

    def check(row, wanted):
        if row["observation"] != wanted or not matches_effects(row, wanted["journal"], wanted["replies"]):
            disagreements.append(row["id"])
        rows.append(row)

    def control_expectation(outcome, journal):
        lookups = []
        for event in journal:
            match event:
                case ["lookup", tenant, local_id, found]:
                    lookups.append({"tenant": tenant, "id": local_id, "found": found})
        return {"outcome": outcome, "journal": journal, "lookups": lookups, "replies": []}

    pair = prereg["archive"]["pair"]
    for name in (*pair, *(key for key in oracle if key not in pair)):
        row = service_case(name, "archive_cases", oracle[name])
        check(row, expected[name])

    for control in prereg["miss_controls"]:
        base = oracle[pair[0]]
        inputs = {"query": base["query"], "caller": base["caller"], "sink": {**base["sink"], **control["sink"]},
                  "schedule": {"before_reply": [control["signal"]]} if control["signal"] else {}}
        row = service_case(control["id"], "miss_controls", inputs)
        check(row, control_expectation({"status": 403, "code": "unavailable"}, control["expected_journal"]))

    for control in prereg["append_controls"]:
        check(append_case(control, oracle), control_expectation(control["outcome"], control["expected_journal"]))

    for control in prereg["authority_controls"]:
        check(authority_case(control, oracle), control_expectation("unavailable", control["expected_journal"]))

    counts = Counter()
    for row in rows:
        counts[row["lane"]] += 1
        for effect, occurrences in row["effects"].items():
            counts[effect] += len(occurrences)
    exact = dict(counts) == prereg["required_counts"] and not disagreements
    return {"status": "passed" if exact else "unexpected-difference", "profile": prereg["profile"],
            "rows": rows, "counts": dict(counts), "disagreements": disagreements}
