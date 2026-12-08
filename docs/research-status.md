# Rindr research status

Updated December 8, 2026.

Rindr is testing whether Python-style development can coexist with mandatory security checks and narrowly scoped dependency permissions. The first experiments use owned, synthetic workloads so that allowed actions and denied effects can be checked directly.

## Reproduce the public experiments

### Policy and dependency model

The model checks 25 prewritten cases against expected outcomes and ordered events. A formatter with an empty effect request is admitted and returns a display fixture. A formatter asking for file authority above its limit is refused at admission, and a request to the broker under the formatter's identity is denied. Other cases check tenant-bound reads, request-bound replies, policy revocation, and cancellation. All file, account, and reply effects in this experiment are modeled in memory.

Use the command in the README to run the comparison. On systems with `cmp`, this command also checks the full output against the recorded run.

```sh
python3 research/experiments/phase-0/model.py | cmp - research/experiments/phase-0/results.json
```

- [Model source](../research/experiments/phase-0/model.py)
- [Expected cases](../research/experiments/phase-0/expected.csv)
- [Recorded outcomes](../research/experiments/phase-0/results.json)

### Information-flow proof

For programs admitted by this model's checker, the theorem `public_exact_trace` states that changing the secret bit while keeping the program and public input fixed preserves the sequence of public events and the normal, return, or typed-fault outcome. The proof covers the included sequential Boolean language. Timing, concurrency, and real system I/O require separate models and tests.

With Lean 4.36.0 available, run the following from the repository root. The proof directory contains an Elan toolchain pin.

```sh
(
  cd research/experiments/phase-0-e01-proof &&
    lean --trust=0 -DwarningAsError=true Core.lean
)
```

A successful run exits with status zero and reports the theorem's Lean axioms, `propext` and `Quot.sound`. [Proof source](../research/experiments/phase-0-e01-proof/Core.lean)

## Work in progress

| Research area | Evidence so far | Scope |
| --- | --- | --- |
| Request-bound data release | A separate in-memory service adapter matched 22 typed traces and status results from a Lean model. | Serial synthetic requests and an in-memory store. Transport and concurrent requests are open. |
| Dependency isolation | A local Apple Silicon trial using an Apple App Sandbox helper matched 14 cases. The sandboxed helper was denied direct reads, appends, and loopback connections while an explicitly passed read-only descriptor worked. | One helper and sandbox profile on one macOS ARM64 host. Cross-platform and arbitrary worker qualification are open. |
| Source and portable execution | The draft core specification defines admission checks and the order of selected effects. | Source syntax, artifact format, and end-to-end enforcement are under development. |

The table summarizes results recorded in the wider research work. This preview provides the source, fixtures, and commands for the two public experiments above.

## Next prototype

1. Define a small Python-readable source subset and a portable artifact for it. Compare the admission decision and effect trace across the two paths.
2. Run a Python dependency in an isolated worker with typed, bounded messages. Check both the effects denied by default and the narrowly granted capabilities that must still work.
3. Migrate a small Python command-line workload. Measure supported features, effort to port, runtime cost, and security outcomes. Use matched tasks to evaluate whether coding assistants can write working Rindr programs that preserve the required security boundaries.
