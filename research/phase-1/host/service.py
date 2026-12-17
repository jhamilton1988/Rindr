"""Map the typed host's permitted outcomes to the owned service statuses."""

from dataclasses import dataclass

from host import AccountKey, Binding, Denied, Host, ReplyOutcome


@dataclass(frozen=True, slots=True)
class ServiceOutcome:
    status: int
    code: str


BAD_REQUEST = ServiceOutcome(400, "bad-request")
UNAVAILABLE = ServiceOutcome(403, "unavailable")
RESPONSES = {
    Denied.UNAVAILABLE: UNAVAILABLE,
    ReplyOutcome.MISSING: ServiceOutcome(404, "missing"),
    ReplyOutcome.DELIVERED: ServiceOutcome(200, "delivered"),
}


def handle(query: object, sink: Binding, host: Host) -> ServiceOutcome:
    if type(query) is not dict or set(query) != {"tenant", "id"}:
        return BAD_REQUEST
    try:
        resource = AccountKey(query["tenant"], query["id"])
    except ValueError:
        return BAD_REQUEST

    grant = host.authorize_read(resource, host.caller)
    if isinstance(grant, Denied):
        return UNAVAILABLE
    lookup = host.read(grant)
    if isinstance(lookup, Denied):
        return UNAVAILABLE
    return RESPONSES[host.reply(lookup, sink)]
