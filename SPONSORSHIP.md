# Supporting Rindr

Rindr is an Apache-2.0 programming language research project for developers who want to keep the readability of Python while putting explicit limits on what applications and dependencies can do.

Today, a project may need a library to transform a single file. The library has no reason to see every other file the application can open. Rindr is investigating how a developer could grant just that one operation, keep the restriction through compilation and check the outcome independently.

**The priority for sponsorship is a reproducible comparison between the language model and a working compiler.** It would give developers, maintainers and independent reviewers a shared way to test the same security decision across different execution paths.

## Review the work in five minutes

1. [See the public results](docs/research-status.md). The tables identify the experiments you can repeat and the wider results that still need a public reproduction.
2. [Run the Phase 1 host study](https://github.com/jhamilton1988/Rindr/tree/phase-1-research/research/phase-1#run-the-host-study) with Python 3.11 or later. Changing the reply destination is enough to change what a service may reveal about a missing record.
3. [Inspect a changed write condition](https://github.com/jhamilton1988/Rindr/blob/phase-1-research/research/phase-1/cases/serial/index.csv). The final two rows show why a compiled program can pass a structural check and still be refused.

## What support could fund

| Priority | Work sponsorship could support | Proposed public deliverable |
| --- | --- | --- |
| **1. Verify the compiler path** | Engineering and independent review of the link between source, compiled instructions and the runtime. | A small reproducible comparison with a permitted write, a denied write and an altered artifact. Include the input, expected result, observed effects and any discrepancies. |
| **2. Test dependency isolation** | Platform engineering and access to native test machines. | A file-processing demonstration with a single granted input. Record allowed work, denied requests, resource limits, startup cost and memory use for each tested host. |
| **3. Measure migration effort** | Developer time to port a small Python command-line application and document the experience. | A worked migration with supported features, remaining Python dependencies, behavior comparisons, porting effort, performance and a rollback path. |

These are proposed scopes. Funding levels, schedules and acceptance criteria would be agreed for a particular sponsorship. Access to native Linux x86-64 test hardware and independent compiler or formal-methods review would also be valuable.

## How to evaluate a milestone

A useful result includes the exact revision, the environment, the inputs, the commands and the observed outputs. A reviewer should be able to check both the permitted operation and the corresponding denial. Where the evidence falls short, the report should identify the gap and the next test. Findings that narrow a claim are worth publishing.

## Get in touch

For a nonconfidential sponsorship or research inquiry, [open a GitHub issue](https://github.com/jhamilton1988/Rindr/issues/new) with the area you would like to support and the outcome you would like to evaluate. Issues are public. Please keep personal details, financial information and sensitive security reports out of them.

[Project overview](README.md) · [Roadmap](ROADMAP.md) · [License](LICENSE)
