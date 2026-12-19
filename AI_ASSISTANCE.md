# AI assistance and verification

This project was developed interactively by Christopher Williamson with
substantial assistance from ChatGPT. The assistance included mathematical
discussion, draft proof and exposition development, Lean implementation,
debugging, and repository preparation. This file records that assistance
without attributing a detailed discovery history that has not yet been
independently reconstructed.

Christopher directed the project, asked mathematical and specification
questions, reviewed the sections marked VERIFY in the specification packet,
and ran successive Lean builds and axiom audits. Historical records state
which checks were reported by him and which were run in the assistant's
workspace. [REVIEW_STATUS.json](REVIEW_STATUS.json) records his approval of
the existing specification on 24 November 2026 and distinguishes it from
subsequent assistant comparisons of the implementation with that specification.

The source code, pinned dependencies, build results, axiom checks and
kernel replay provide reproducible evidence for formal validity. Each
verification record applies to the source version it identifies. An AI's
approval, an informal proof draft, or an assistant's statement that a theorem
is correct is not a substitute for those checks. Readers should separately
inspect the definitions and final theorem statements to assess their intended
meaning; see [the review guide](docs/REVIEW_GUIDE.md).

The repository is public and distributed under the
[Apache License 2.0](LICENSE). No independent external mathematical review
is recorded. The project makes no claim of historical priority for
AI-assisted mathematics or exact reproducibility of the interactive
discovery process. Documentation updates preserve the recorded scope and
date of human specification review; they do not constitute a new approval.

## Constant ceiling

The December integration reuses the 21 modules from the constant-ceiling
companion. ChatGPT added a proof of the finite comparison between the two
labelled populations and combined the bounds into one event over arities
and fields. [The statement review](docs/BAND_REVIEW.md) is pending.
The [machine checks](verification/band_2026_12_20/STATUS.md) cover the
conditional limit theorems. Korshunov’s concentration theorem remains an
explicit hypothesis. The November approval concerns the original results.
