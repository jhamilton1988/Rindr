# Rindr

Rindr is a research project building a security-first programming language with Python-like syntax. The long-term goal is to make it practical to migrate existing Python programs and enforce the same security rules whether code runs from source or as a compiled artifact.

Third-party dependencies are a central part of the design. Rindr is exploring deny-by-default access to files, the network, and processes. An application would grant each dependency only the authority it needs. Existing Python and native extensions would run in an isolated worker on hosts where that boundary has been verified.

## Run the research preview

Run the following from the repository root with Python 3.9 or later. It uses the standard library and synthetic fixtures.

```sh
python3 research/experiments/phase-0/model.py
```

The command compares every observation to the committed expectations and reports `"cases_checked": 25` on success. The cases cover tenant isolation, stale permissions, cancellation before a write, and whether a dependency can request file access.

| Dependency case | Expected model result |
| --- | --- |
| Admit a formatter that requests no I/O | Returns the display fixture |
| Declare file access beyond the dependency's permissions | Refuses admission with zero file reads |
| Request a file read under the dependency's identity | Denies the request with zero file reads |

The preview also includes a Lean proof of information flow for a small sequential model. The research notes explain how to check the proof and what each experiment establishes. [Research status and roadmap](docs/research-status.md)

## Project status

The current work includes executable models, a draft core specification, and early host experiments. The compiler, runtime, and Python migration tools are future milestones. The project aims to release its specification and core toolchain under an open-source license. License selection is pending.
