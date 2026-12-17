# The first Rindr language profile

[Run the studies](README.md) · [Examples](examples) · [Host interface](host/host.py)

The first profile asks how little language we need to express a useful permission check. It has one authenticated request at a time, two ways to interact with a host and a small set of Boolean expressions. A trusted caller selects the profile and supplies the request context. A program cannot grant itself a permission by declaring an effect.

## One request, two decisions

In [the request handler](examples/request-service.rindr), the host first decides whether it can issue a read grant. A later read checks whether the grant is still current. The program receives an opaque lookup handle for either a hit or a miss. Only the host can turn that handle into a reply.

| Step | S11 | S12 |
| --- | --- | --- |
| Authenticated request | Casey, Cedar, `c1` | Casey, Cedar, `c1` |
| Read | Cedar account 99 is missing | Cedar account 99 is missing |
| Intended recipient | Casey, Cedar, `c1` | Casey, Cedar, `c2` |
| Public outcome | `404 missing` | `403 unavailable` |
| Protected observations | One lookup, zero deliveries | One lookup, zero deliveries |

The reply must match the principal, tenant and request nonce. The host must still authorize it. This is why the check comes before the decision to report a miss. Changing the destination does not undo the lookup. A successful reply for an existing account delivers only the selected fields.

For a different ordering, compare the `miss-revoked-before-read` and `miss-revoked` rows in the [serial index](cases/serial/index.csv). Revocation at the read check prevents the lookup. Revocation at the reply check leaves the lookup in the record and prevents release.

## Which source programs are in scope?

The serial profile is `rindr-phase-1-serial-host-v1`. One ASCII file contains one synchronous function with one `@effects(...)` declaration. The function takes five positional arguments without defaults. Names can vary. These are the roles, in order.

| Form | Inputs | Result | Declared operations |
| --- | --- | --- | --- |
| [Service](examples/request-service.rindr) | Account key, caller, reply destination, public Boolean, secret Boolean | `ReplyStatus` | `authorize_read`, `read`, `reply` |
| [Writer](examples/append.rindr) | Ledger key, caller, row text, public Boolean, secret Boolean | `AppendStatus` | `authorize_append`, `append` |

Every required operation appears exactly once in the declaration. Declaration order can vary. The execution order and the origin of each operand are fixed. The service must read with the grant it obtained and reply with the resulting lookup. The writer must use its own append grant and may place one public guard between authorization and the append.

The body can also bind a fresh local name to a Boolean expression before or between operations. Only Boolean parameters and earlier Boolean locals can appear in these expressions.

```text
expression  ::= negation ("and" negation)*
negation    ::= "not" negation | equality
equality    ::= atom ["==" atom]
atom        ::= NAME | "True" | "False" | "(" expression ")"
```

The checker treats literals as public. Negation keeps the input label. An equality or conjunction is secret if either input is secret. A secret value may be computed locally. It cannot decide whether a write occurs. The checker examines even the bindings whose values the program never uses.

## What makes a compiled form acceptable?

The model calls the translation from a checked program to typed instructions *lowering*. It substitutes the expressions behind local names, discards unused pure calculations after checking them and puts the operations in a canonical order. [Expected instructions for all four serial examples](examples/serial-artifacts.json)

| Source | Expected instructions | Effect of a false public input with a live grant |
| --- | --- | --- |
| [Guarded](examples/append.rindr) | Authorize, check the public condition, append | Skip the append |
| [Inverted](examples/append-inverted.rindr) | Authorize, check the negated condition, append | Append the row |
| [Unguarded](examples/append-unguarded.rindr) | Authorize, append | Append the row |

A shape check can accept each instruction list. The verifier also compares the submitted list with the exact translation of the selected source. In [`drop-guard`](cases/serial/Corpus.lean#L497-L506) the source is guarded and the submitted artifact omits the guard. It passes the shape check and fails the source comparison with `notLowering`. Neither a grant nor a ledger write occurs.

Once execution begins, the order still matters. A denied grant ends the attempt before the guard. A failed guard ends it before the host checks for cancellation at append. Cancellation just before a write prevents it. Cancellation observed after a completed write leaves the row in the ledger.

## A separate early-return experiment

The [extended service](examples/early-exit.rindr) uses `rindr-phase-1-service-early-exit-v1`. It adds one public choice immediately after a successful read. When the condition holds, execution returns `204 no-content`. The lookup remains visible to the protected observer, while the reply operation and its cancellation check never happen. Otherwise the normal reply rules apply.

The declaration still includes `reply` because it remains possible on the continuing path. The [expected instructions](examples/early-exit-artifact.json) retain the check in that exact position. [The separate case index](cases/early-exit/index.csv) includes early returns for both found and missing records.

## Limits

The public observer sees a service status or append result. The protected observer sees actual resource events and reached signals. This model assumes a trusted host, immutable values and a serial attempt. It covers no general loops, package imports, parallel requests, retries, network publication or external binary decoding. [Read the proof scope](README.md#what-the-proofs-cover) before extending a result to a different setting.
