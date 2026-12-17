# Rindr roadmap

**16 December 2026** · [Current status](docs/research-status.md) · [Public research](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1) · [Support the work](SPONSORSHIP.md)

Rindr aims to make a security decision survive the trip from a readable program to a running process. A developer should be able to see what an application and its dependencies can do, why a request was denied and which checks still depend on the platform.

## The next demonstration

Take a small ledger importer. When its public condition permits a write and the caller holds the right grant, it should append one row. Change the grant and it should append nothing. Remove the condition from the compiled artifact and the verifier should refuse the artifact before the importer reaches storage.

The [Phase 1 study](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1/cases/serial) already models the distinction between a well-formed artifact and one that matches its source. The next public milestone would put the same comparison in front of a working compiler and runtime, with reproducible inputs and a record of every effect.

## How to read the phases

Each phase has an evidence requirement. Work can overlap, so a later prototype can exist while earlier claims remain open. The [status report](docs/research-status.md) lists what can be checked today. The table describes what would justify moving forward. Dates and backend choices remain open.

| Phase | Work | Evidence required |
| --- | --- | --- |
| **0 · Research** | Define who is trusted, what an observer can see and which failures matter. Compare candidate designs. | Reviewers can trace each claim to its assumptions, a model or experiment and a stated limit. |
| **1 · Specification** | Specify syntax, types, information flow, effect ordering, errors and the host interface. Define package and cryptographic contracts early. | A small agreed language profile with examples of allowed behavior, required denials and a model that decides between them. |
| **2 · Experimental compiler** | Parse the restricted language, check types and effects, and translate to a typed intermediate form. Identify and lock the inputs. | Deterministic diagnostics with source locations, bounded input handling and comparisons showing which behavior survives translation. |
| **3 · Security prototype** | Exercise scoped permissions, revocation and controlled release in a service and an importer. | For each denial, observe zero prohibited effects and check that the corresponding permitted operation succeeds. Identify which assumptions still belong to the model. |
| **4 · Portable runtime** | Verify external artifacts independently and run them through a host that authorizes individual operations. | Compare source and portable paths, reject malformed or mismatched input before execution, and test resource limits on each named host. |
| **5 · Native execution and JIT** | Compare ahead-of-time, just-in-time and cross-compilation options against the portable reference. | Qualify each mode and target separately. Check guards, faults, generated code, cache validity and performance with protections enabled. |
| **6 · Standard library and services** | Extend storage, HTTP, files, processes, cryptography, logging and templates. | Run a two-tenant service and an importer against named providers. Check failure handling, disclosure, transaction boundaries and resource limits. |
| **7 · Python interoperability** | Report migration gaps and test Python packages in an isolated worker with typed messages. | Reproduce one partial migration with rollback. Measure porting effort, behavior, containment, data transfer and recovery on each supported platform. |
| **8 · Package ecosystem** | Qualify package distribution, isolated builders, offline operation, provenance and grants for each dependency instance. | Rebuild from locked inputs, detect changes to content and permissions, exercise update recovery and obtain independent review. |
| **9 · Weakness coverage** | Map claims to a pinned edition of the Common Weakness Enumeration (CWE). | Record applicability, prevention, detection and remaining exposure separately. Review disputed classifications and avoid counting a parent and child twice. |
| **10 · Production readiness** | Qualify each advertised target, audit the release and document maintenance, rollback and migration. | Independent review, native target runs, reproducible release evidence and regression checks for security, performance and accessibility. |

## Two designs that cross phase boundaries

These proposals affect the first compiler and runtime interfaces even though their full evaluations come later.

### Dependency security and size

Use one versioned format for standard-library and third-party code. Record interfaces, references, initializers and possible effects. Start from the application entry points and retain everything they may need. If a callback, dynamic load or native library makes that set uncertain, retain the uncertain unit and explain why. Compare conventional linker elimination with approaches that reuse summaries across builds.

Authorize the retained work separately. A file processor could receive one read-only handle and no network, process or credential access. Test whether a restricted process or WebAssembly component enforces those limits through host calls as well. Record startup time, memory, throughput and the size of the whole distribution, including workers and providers.

Pin direct and transitive inputs. Verify available publisher and build evidence, keep installation scripts off by default and require review of changes to the lock or grants. Pair a software bill of materials with a record of what actually ships. Distinguish verified removal, present code with no known path, reachable code and unresolved cases. A missing symbol alone cannot establish removal.

### Cryptographic services and policy

Offer secure storage, authenticated transport, sensitive values and narrowly scoped key operations through vetted providers. For example, a package that needs to sign one class of document should receive a signing operation while the provider retains the private key.

Keep secure API defaults available without a flag. The proposed `--crypto-profile` option would select mandatory rules for `modern`, `fips`, `pqc`, `hybrid` or `custom`. Define which operations each policy covers, what must be checked at runtime and when an unresolved requirement must stop the operation. Any authorized exception would need an owner, scope and audit record.

Plan for [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) key establishment and for signatures using [ML-DSA](https://csrc.nist.gov/pubs/fips/204/final) or [SLH-DSA](https://csrc.nist.gov/pubs/fips/205/final). Test interoperability, key rotation, denied key access and provider behavior on each target. Preserve required provider boundaries when removing unused code. For a FIPS profile, identify the [validated module](https://csrc.nist.gov/projects/cryptographic-module-validation-program/validated-modules), configuration and operating environment behind each claim.

## What would change the plan?

If a backend cannot preserve a check, keep that execution mode experimental. If a dependency needs a broader grant, make the increase visible before approval. If isolation carries a high cost, publish the measurements and explore other boundaries while keeping the denial tests in place. Each of these outcomes is useful research.
