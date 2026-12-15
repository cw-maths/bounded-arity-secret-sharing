# Foundation consolidation: verification receipt

**PASS — fresh checks completed 07 December 2026 at 17:41:06 Hong Kong time.**

The existing verification command `bash scripts/verify.sh --fresh-build` completed successfully in 10.8 minutes. These are newly run checks, not a restatement of the November records.

## Checked scope

The mathematical development is unchanged from public main at `08d2613ba23ab629cb86d31b0152bcab9b1c8eff`. All **42** proof, configuration and verification-tooling hashes in the [recorded release manifest](../release_sources.json) still match. That set covers every Lean source. All **nine** downloaded dependency revisions match `lake-manifest.json`; details are in [source-check.json](source-check.json).

This checkpoint consolidates documentation for the existing results. It adds no mathematical result and does not import the constant-band/almost-all development.

## Fresh results

| Check | Observed result | Evidence |
| --- | --- | --- |
| Pinned environment | Lean 4.36.0, compiler commit `611c117`; committed mathlib revision | [Environment](environment.txt) |
| Fresh source build, warnings treated as failures | Passed; 7,458 jobs; zero warnings | [Build log](build.log) |
| Readable theorem types and axiom dependencies | Passed | [Declaration audit](declaration-audit.log) |
| Automatic project-wide axiom allowlist | Passed; 691 declarations; zero violations | [Machine audit](axiom-audit.json) |
| Fresh-environment kernel replay, including imports | Passed | [Replay log](kernel-replay.log) |
| Full verification script | Exit code 0 | [PASS marker](PASS.txt), [full transcript](full-verification.log), [machine receipt](STATUS.json) |

The axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`. The automatic audit tool was pinned to commit `46024e005996495c65ef609368e11ab39c4222e3`.

## Meaning and limits

The replay checks the stored declarations and imports again using the **same Lean kernel implementation**. It is not an independent implementation of the logic. The saved replay log is short because the checker prints its target and reports failure through its exit status.

Machine verification establishes the formal statements. Reviewing their definitions, hypotheses and quantifiers establishes whether they express the intended mathematics. The prior human specification approval is preserved; this receipt records no new human approval or external mathematical review. The November evidence remains intact.

## Documentation checks

The consolidated guide was compared with the source definitions and theorem statements, including a separate assistant semantic review. Relative links, section anchors, source declaration links, Markdown structure, citation metadata, and preservation of the prior review records were checked. The [documentation check](documentation-check.json) records the final document hashes and mechanical results. This is a review of the existing statements, not a new human approval.
