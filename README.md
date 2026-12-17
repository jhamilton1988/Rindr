# Rindr · Phase 1 research

**Can two versions of a program do the same work under the same permissions?** This branch studies that question for a small Python-like language. It contains the reference host, five source examples, Lean proofs and the case files needed to check them.

[Research guide](research/phase-1/README.md) · [Language profile](research/phase-1/profile.md) · [Project status](docs/research-status.md) · [Roadmap](ROADMAP.md) · [Sponsorship](SPONSORSHIP.md)

## Start with a missing record

A service looks up an account. The caller is allowed to read it, but the account does not exist. If the reply is still bound to the request, the caller can learn that the account is missing. Change only the destination’s request identifier and the service must withhold that answer.

| Case | Backing lookups | Modeled status | Records delivered |
| --- | ---: | --- | ---: |
| S11 · original request | 1 | `404 missing` | 0 |
| S12 · different request | 1 | `403 unavailable` | 0 |

[Run the pair with Python](research/phase-1/README.md#run-the-host-study) · [Inspect the equations for both cases](research/phase-1/cases/serial/Pair.lean)

## Explore the research

| Question | Where to look |
| --- | --- |
| Which operations can a program request? | [Annotated profile](research/phase-1/profile.md) and [example programs](research/phase-1/examples) |
| What if a compiled write loses its condition? | [Serial study with 50 cases](research/phase-1/cases/serial/index.csv) and [artifact verification](research/phase-1/proofs/Lowering.lean) |
| What if a service returns before releasing data? | [Early-return study with 108 cases](research/phase-1/cases/early-exit/index.csv) and [control-flow proofs](research/phase-1/proofs/EarlyExit.lean) |
| Which claims hold beyond the examples? | [Proof guide and limits](research/phase-1/README.md#what-the-proofs-cover) |
| How can I check the files myself? | [Run the host study](research/phase-1/README.md#run-the-host-study) or [run all Lean checks](research/phase-1/README.md#check-the-lean-proofs-and-cases) |

The proofs start with a mathematical representation of each program. The Python model runs on synthetic data in memory. The public materials support research and independent review. The full compiler, runtime and deployment infrastructure remain outside this branch.

[Main project page](https://github.com/jhamilton1988/Rindr/tree/main) · [Phase 0 preview](docs/research-status.md#reproduce-the-phase-0-preview) · [Apache License 2.0](LICENSE)
