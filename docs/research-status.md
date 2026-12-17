# Rindr research status

**16 December 2026** · [Roadmap](../ROADMAP.md) · [Sponsorship](../SPONSORSHIP.md) · [Phase 1 research](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1)

The first language profile now has a precise answer to a small question. If a service checks a permission, reads a record and then tries to reply, what must still be true before it releases the answer? Our current work follows that question through the compiler and runtime. The main open problem is showing that the running verifier enforces the conditions in the model.

## Evidence you can check today

| Study | What you can reproduce | Scope |
| --- | --- | --- |
| [Phase 0 policy model](../research/experiments/phase-0/model.py) | 25 expected outcomes and event traces, including tenant checks, cancellation and dependency permissions | Synthetic operations in Python |
| [Phase 0 information flow](../research/experiments/phase-0-e01-proof/Core.lean) | A Lean proof that varying a secret bit preserves the public trace and outcome of an admitted program | Sequential Boolean language |
| [Phase 1 host](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1#run-the-host-study) | 12 service cases, 4 additional lookup misses, 5 append cases and 4 checks on the origin of permissions | Python reference host with owned in-memory data |
| [Phase 1 serial profile](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1/cases/serial) | 34 matched source and artifact executions, 10 refused sources and 6 refused artifacts | 50 cases beginning with normalized program terms |
| [Phase 1 early return](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1/cases/early-exit) | 88 matched executions, 13 refused sources and 7 refused artifacts | Separate 108-case extension. In 30 cases the service performs a lookup and then skips the reply. |

The studies deliberately reuse scenarios. Adding their counts would overstate coverage. The public Python runs and all four Phase 1 Lean case files were checked for this update. [Reproduction guide and proof scope](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1)

## Reproduce the Phase 0 preview

### Policy and dependency model

Run from the repository root with Python 3.9 or later. On systems with `cmp`, the second command also compares the full output with the recorded run. A successful comparison exits with status zero and prints nothing.

```sh
python3 research/experiments/phase-0/model.py
python3 research/experiments/phase-0/model.py | cmp - research/experiments/phase-0/results.json
```

[Model](../research/experiments/phase-0/model.py) · [Expected cases](../research/experiments/phase-0/expected.csv) · [Recorded output](../research/experiments/phase-0/results.json)

### Information flow

With Lean 4.36.0 installed, run the following from the repository root. The proof directory contains an Elan toolchain pin.

```sh
(
  cd research/experiments/phase-0-e01-proof &&
    lean --trust=0 -DwarningAsError=true Core.lean
)
```

For a fixed admitted program and public input, `public_exact_trace` proves that changing the secret bit preserves the ordered public events and the normal, return or typed-fault outcome. The command reports the Lean axioms `propext` and `Quot.sound`. The result excludes timing, concurrency and real system I/O.

## Wider project progress

These are project-reported results from separate experimental builds. The compiler, platform adapters and their full qualification records are outside this public preview. Only the studies above can be replayed from this repository today.

| Work | Result to date | Remaining question |
| --- | --- | --- |
| Specification and compiler | On 8 December the project selected the serial request and append forms for its first experimental compiler. The early-return extension remains a separate study. | How far can the language grow while retaining useful diagnostics and an independently checkable artifact? |
| Service and importer | An earlier in-memory adapter matched 22 typed traces. Later Rust experiments exercised request-bound replies and a small SQLite importer through restarts and concurrent writes. | What changes under other storage engines, deployment hosts and concurrent requests? |
| Source and portable execution | A macOS ARM64 Rust study compared 111 pairs per build configuration. It recorded 78 byte-identical admissions and 33 matching refusals. A separate comparison matched 42 runtime traces against the Python reference. | Do the executable verifier and runtime preserve the modeled rules at each step? Matching examples alone cannot answer that. |
| Dependency isolation | One Apple App Sandbox helper on macOS ARM64 matched 14 checks, including denial of direct file reads, writes and loopback connections, and success with a supplied read-only descriptor. | Other hosts, real Python dependencies and native extensions still need separate qualification. |
| Local project execution | A restricted project profile with no guest I/O has results on macOS ARM64 and Linux ARM64. Linux x86-64 has a compatibility run under emulation. | Native Linux x86-64 evidence is still outstanding for this profile. |

## Active work and next public evidence

1. **Connect the model to the verifier.** Follow stored values and control flow through the actual implementation. Record what is proved about a mathematical model, what is observed in a running program and where the two still need to be connected.
2. **Publish a compiler comparison.** Start with one allowed write, a denied write and a changed artifact. Show the inputs, diagnostics and ordered effects for both routes, including any differences.
3. **Measure the cost of limiting authority.** Compare an isolated dependency with a baseline on named hardware. Report denied operations alongside successful work, startup time, memory and throughput.

Rindr has no general production security or platform guarantee. The proposed package controls and cryptographic policy profiles are [design work](../ROADMAP.md#two-designs-that-cross-phase-boundaries).
