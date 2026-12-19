# Constant-ceiling verification

20 December 2026 · [Source revision](https://github.com/cw-maths/bounded-arity-secret-sharing/commit/2e3e0cfd7d225e3eb1f186ddd0025ae4413a04af) · [Statement review](../../docs/BAND_REVIEW.md)

The proof revision builds on `5cfacdaf93f9df40ec2cc59331212fea0e81a80d`. All existing proof modules and dependency pins are unchanged. The root imports the added results, the readable audit includes them, and the verification script checks Band module coverage.

## Source comparison

All 21 modules in the archived `BoundedArity/Band` directory were carried over byte for byte. The two additions are [Slices.lean](../../BoundedArity/Band/Slices.lean) and [Simultaneous.lean](../../BoundedArity/Band/Simultaneous.lean). They establish the finite comparison between populations and put the arity and field quantifiers inside a single event.

All nine dependency checkouts matched [lake-manifest.json](../../lake-manifest.json). The [file manifest](SHA256SUMS) covers all Lean files, the toolchain and Lake configuration, the verification script and the workflow. From the repository root, run `sha256sum -c verification/band_2026_12_20/SHA256SUMS` to check those files.

## Local checks

The command `bash scripts/verify.sh --fresh-build` ran against the source revision linked above. The [machine record](STATUS.json) gives the return code, times, commit, tree and counts.

| Check | Result | Record |
| --- | --- | --- |
| Pinned toolchain | Lean 4.36.0, compiler `611c117` | [Environment](environment.txt) |
| Clean project build | 7,508 jobs, warnings treated as errors | [Build log](build.log) |
| Endpoint statements and axiom dependencies | Original and added results | [Declaration report](declaration-audit.log) |
| Coverage of the Band modules | 243 theorem declarations across all 23 modules, including generated and private theorems | [Band report](band-audit.log) |
| Project-wide transitive axiom audit | 1,025 declarations, zero violations | [Machine audit](axiom-audit.json) and [tool revision](axiom-audit-tool-commit.txt) |
| Fresh Lean kernel replay | Includes imported proof objects | [Replay log](kernel-replay.log) and [completion marker](PASS.txt) |

The kernel replay uses the same Lean kernel implementation as compilation, starting in an empty environment. These records concern the local run. Hosted checks have their own status on GitHub.

## Scope

The only foundational dependencies reported by the project-wide audit are `propext`, `Classical.choice` and `Quot.sound`. The finite results, including `sliceFraction_le_simultaneous`, need no concentration theorem. The limiting statements take the central slice count as a mathematical hypothesis. Lean verifies the reduction, and Korshunov’s theorem itself remains external.

Human review of R7–R10 is pending. The earlier approval and verification records retain their original scope.
