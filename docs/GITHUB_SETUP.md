# Repository setup and review workflow

The maintained public repository is
[cw-maths/bounded-arity-secret-sharing](https://github.com/cw-maths/bounded-arity-secret-sharing).
The project is distributed under the [Apache License 2.0](../LICENSE).

For the mathematics, start with the
[definitions and results guide](REVIEW_GUIDE.md). Reading that guide requires
neither a Lean installation nor a local checkout. The steps below are for
reproducing checks or changing the project.

## Get a checkout

With Git and the [Lean toolchain manager](https://lean-lang.org/install/)
installed, run:

```sh
git clone https://github.com/cw-maths/bounded-arity-secret-sharing.git
cd bounded-arity-secret-sharing
git status
git rev-parse HEAD
```

An existing checkout can be used directly. Check its branch and working-tree
status before updating it. Record the commit hash when discussing a result
or its verification.

The Lean version and all dependency revisions are pinned in `lean-toolchain`
and `lake-manifest.json`. Keep these pins when reproducing a recorded check.

## Reproduce verification

From the repository root:

```sh
lake exe cache get
bash scripts/verify.sh --fresh-build
```

The first command obtains compiled dependencies at their committed versions.
The second rebuilds this project's sources, treats warnings as failures,
prints the selected theorem types and their axiom dependencies, checks the
project-wide axiom allowlist, and replays the logical declarations through
Lean's kernel in a fresh environment. Replay uses the same Lean kernel
implementation as compilation.

Fresh verification removes only this project's build output and retains the
dependency caches. Generated logs are in `.verification/`, which Git ignores.
A successful run creates `.verification/PASS.txt`; the script removes an old
pass marker before starting its checks.

Use the repository's [Actions page](https://github.com/cw-maths/bounded-arity-secret-sharing/actions)
to inspect a hosted **Verify Lean proofs** run for the exact commit under
review. Local verification records and hosted
runs each provide evidence for their identified source revision. Historical
records in `verification/` retain their original dates and scope.

## Review or extend the project

Use a branch for a proposed change. Preserve the existing mathematical
definitions and public declaration names when a change only improves
documentation or organization.

The [review guide](REVIEW_GUIDE.md) and [band supplement](BAND_REVIEW.md) cover the definitions,
principal results, hypotheses and formalized scope. When adding a result,
update that guide alongside the implementation and link to its actual Lean
declaration. Clearly identify any external mathematical premise.

Keep machine verification and human specification review separate:

- A successful build and axiom audit check the formal declarations.
- A mathematical review checks that their definitions and hypotheses express
  the intended claims.
- A change to the intended statement needs its own review record. Existing
  approvals retain their original scope and date.

The project root `BoundedArity.lean` imports the maintained proof modules.
The verification script audits declarations in its imported project modules;
the readable audit in `AxiomAudit.lean` lists selected statements for inspection.
[BandAudit.lean](../BandAudit.lean) additionally checks coverage of all Band source files.
When extending the project, include new modules in the root import graph and
keep the readable statement list current.

Before proposing a change, check the diff and run the verification appropriate
to it. Changes to Lean sources or proof imports use the full command above.
For documentation changes, check the mathematical correspondence, declaration
names and links; the recorded proof checks still apply to their identified
unchanged source files.

## Share and cite a revision

Share the repository link, the exact commit, and the relevant result's link
in the review guide. [CITATION.cff](../CITATION.cff) contains the software
citation metadata, and [AI_ASSISTANCE.md](../AI_ASSISTANCE.md) records the
development assistance and review provenance.

This workflow replaces the initial private-repository upload instructions.
The original preparation and verification records remain available in the
repository history and in the dated `verification/` records.
