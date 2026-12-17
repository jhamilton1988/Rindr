# Checking the Phase 1 research

[Language profile and worked examples](profile.md) · [Project status](../../docs/research-status.md) · [Roadmap](../../ROADMAP.md)

Two services can return the same status for very different reasons. A denied read should leave the store untouched. A denied reply may come after the store has already answered a query. To distinguish those cases we record the result **and the effects in order**.

The first study covers a request handler and a ledger writer. A separate extension asks what changes if a service can return early. The project selected the serial profile for its first experimental compiler on 8 December 2026. The extension remains an experiment.

## Run the host study

Use Python 3.11 or later and a POSIX shell at the root of the `phase-1-research` checkout. This exercise uses the standard library and synthetic data held in memory. It runs independently of Lean.

```sh
(
  cd research/phase-1/host || exit 1
  python3 -B -E -s -S - <<'PY'
import json
from pathlib import Path
from conformance import run

fixtures = json.loads(Path("fixtures.json").read_text(encoding="utf-8"))
result = run(fixtures["plan"], fixtures["cases"], fixtures["expected"])
for row in result["rows"][:2]:
    print(row["id"], row["observation"]["outcome"])
print(result["status"], result["counts"])
raise SystemExit(result["status"] != "passed")
PY
)
```

The first rows should show `S11` with `404 missing` and `S12` with `403 unavailable`. The final line should start with `passed`. The runner checks 12 service requests, 4 further lookup misses, 5 append cases and 4 controls on who issued a permission. Across these 25 cases it observes 13 lookups, 2 deliveries, 2 appends and 9 cancellation or revocation signals.

Follow the [inputs and expectations](host/fixtures.json) into the [service](host/service.py), [host interface](host/host.py) and [memory host](host/in_memory.py). The [comparison](host/conformance.py) checks the outcomes and resource events. A passing result describes this adapter on these inputs. Python object identity here models which host issued a handle. Production isolation requires its own enforcement boundary.

## Read the two case studies

| Study | Matching executions | Source refusals | Artifact refusals | Cases | Lean equations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Serial service and append](cases/serial/index.csv) | 34 | 10 | 6 | 50 | 282 |
| [Early return](cases/early-exit/index.csv) | 88 | 13 | 7 | 108 | 729 |

Each study starts with S11 and S12. The remaining cases are in its `Corpus.lean`. In each index, `first_line` points to the case comment in the named file. A `paired` row compares direct execution with execution of the translated form. A refusal identifies the check that stopped the submitted program or artifact. Its exit column is empty because the program never ran. Event counts describe the artifact path once per case.

- **Serial study.** On each execution path there were 17 lookups, including 10 misses, 3 deliveries, 4 appends and 11 signals. Compare the [request pair](cases/serial/Pair.lean) with [the changed guard cases](cases/serial/Corpus.lean#L497-L516). In the latter cases the submitted instructions have a permitted shape, but differ from the instructions prescribed by the source.
- **Early-return study.** Each path recorded 60 lookups, including 32 misses, 6 deliveries and 24 signals. In 30 cases the service returned `204 no-content` after a lookup without calling reply. Compare [the original pair](cases/early-exit/Pair.lean) with [the same requests stopped early](cases/early-exit/Corpus.lean#L507-L530).

The two studies share inputs. Each equation checks one property of a case. Neither equation counts nor case counts measure the fraction of all possible programs covered.

## Check the Lean proofs and cases

Use Lean 4.36.0, the version in the [toolchain pin](../experiments/phase-0-e01-proof/lean-toolchain). Run from the repository root in a POSIX shell. The commands use a temporary directory so the checkout stays clean. With the toolchain already installed, the checks require no package downloads.

```sh
(
  set -eu
  work=$(mktemp -d)
  cp research/experiments/phase-0-e01-proof/Core.lean "$work/"
  cp research/experiments/phase-0-e01-proof/lean-toolchain "$work/"
  cp research/phase-1/proofs/*.lean "$work/"
  cp -R research/phase-1/cases "$work/"
  cd "$work"
  export LEAN_PATH="$PWD"
  lean --version
  for mod in Core Ordered Reply Profile Lookup Source Lowering Scope EarlyExit
  do
    lean --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  done
  for study in serial early-exit
  do
    for part in Pair Corpus
    do
      echo "Checking $study/$part"
      lean --trust=0 -DwarningAsError=true "cases/$study/$part.lean"
    done
  done
  echo "All four case files checked. Temporary files are in $work"
)
```

The modules print the axioms used by selected theorems. The reported sets contain only `propext`, `Classical.choice` and `Quot.sound` or subsets of them. The command stops at the first failure. A successful run ends with `All four case files checked` and the temporary directory location. You can discard that directory afterward.

The case files contain concrete program terms and expected equations. Lean checks each `example` by reduction. The [CSV indexes](cases) help readers locate the equations. They are summaries of observations and are outside the proof.

## What the proofs cover

| Question | Proof and scope |
| --- | --- |
| How are public observations defined? | [Core](../experiments/phase-0-e01-proof/Core.lean), [ordered operations](proofs/Ordered.lean), [replies](proofs/Reply.lean) and [the first profile](proofs/Profile.lean) define the earlier models used by the studies. |
| When may a lookup miss be reported? | [Lookup](proofs/Lookup.lean) includes `missing_requires_current_binding` and `denied_release_preserves_prior`. [Source](proofs/Source.lean) checks the host operation sequence and declared effects. |
| What binds an artifact to its source? | [Lowering](proofs/Lowering.lean) proves that a verified artifact matches the prescribed translation and that lowering preserves the modeled result for an admitted program. |
| Can the secret Boolean change the result? | [Scope](proofs/Scope.lean) proves equality for the admitted source and verified artifact, with the program, public bit and host inputs fixed. |
| What does early return skip? | [EarlyExit](proofs/EarlyExit.lean) proves properties of the stop condition, absence of reply delivery on the stopped path and preservation of results across translation. |

The formal model begins with normalized program terms. The [source examples](examples) and JSON instruction lists illustrate that representation. These checks do not run a parser over the source files or certify a compiler binary. The observations exclude execution time, memory use, concurrency and real transport behavior.

## Check file integrity

From the repository root, use `shasum -a 256 -c research/phase-1/SHA256SUMS` or `sha256sum -c research/phase-1/SHA256SUMS`. The [manifest](SHA256SUMS) covers the sources, toolchain pin, fixtures, case files and indexes used here. It lets you check for differences against this checkout. Use a trusted Git revision to identify the publication.
