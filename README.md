# Rindr

**A programming language research project exploring how much authority a program needs to do its job.**

Rindr (pronounced *RIN-der*) pairs Python-like syntax with explicit rules for data access and side effects. The goal is to let developers move Python workloads over in stages, with the same rules for source code, compiled programs and their dependencies.

[Current status](docs/research-status.md) · [Roadmap](ROADMAP.md) · [Phase 1 research](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1) · [Sponsorship](SPONSORSHIP.md)

## What can a program reveal when a record is missing?

Imagine a service that looks up an account for a customer. The lookup succeeds, but there is no matching record. Can the service tell the recipient that the account is missing?

In Rindr’s first service model, permission to read and permission to release a result are separate decisions. Change just the request identifier on the reply destination and the answer changes.

| Case | Authorized lookups | Modeled response | Records delivered |
| --- | ---: | --- | ---: |
| Reply belongs to the original request | 1 | `404 missing` | 0 |
| Reply belongs to a different request | 1 | `403 unavailable` | 0 |

[Run this pair in Python](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1#run-the-host-study) or [inspect the Lean equations](https://github.com/jhamilton1988/Rindr/blob/phase-1-research/research/phase-1/cases/serial/Pair.lean). Both use synthetic data. The status codes describe model outcomes.

## Try the public preview

From the repository root, run the policy model with Python 3.9 or later. It uses only the standard library.

```sh
python3 research/experiments/phase-0/model.py
```

Look for `"cases_checked": 25`. The model compares observed events with [prewritten expectations](research/experiments/phase-0/expected.csv). One case lets a formatter return a display value. Two more check that it cannot claim file access or read a file under its own identity. All effects in this exercise happen in memory.

## Where the project stands

Rindr is in **experimental research**. This repository provides models, proofs and reproducible examples. A production compiler and runtime are still ahead.

- **On this branch** you can [check the policy model and a Lean proof](docs/research-status.md#reproduce-the-phase-0-preview) about what a public observer can see.
- **On [`phase-1-research`](https://github.com/jhamilton1988/Rindr/tree/phase-1-research)** you can inspect five example programs, run the reference host, and check how the model handles a changed guard or an early return.
- **In the wider project** work is underway on a restricted compiler, a portable verifier and comparisons between the model and the executing runtime. The [status report](docs/research-status.md) separates those results from the public reproductions.

## Supporting Rindr

The next useful milestone is a public comparison of the same program through source and compiled paths. A reviewer should be able to see exactly which operations happened, including when the program was refused. [See the proposed sponsorship milestones and how to help](SPONSORSHIP.md).

## License

Rindr is available under the [Apache License, Version 2.0](LICENSE).
