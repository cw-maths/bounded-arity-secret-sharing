# Bounded-arity information inequalities in secret sharing

Lean 4 formalization developed by Christopher Williamson with substantial
ChatGPT assistance.

For fixed arity, how large a lower bound on the maximum share can the
information and rank relaxations certify?

| Scope | Upper bound on the relaxation | Lean status |
| --- | --- | --- |
| [Every access structure](docs/REVIEW_GUIDE.md), $r\ge2$ | $1+c_r(N-1)$ | Proved |
| [Band of width $w$](docs/BAND_REVIEW.md#v1), $r\ge3$ | $1+2^r(2^r+1)^w$ | Proved |
| [Almost all labelled structures](docs/BAND_REVIEW.md#v5), $r\ge3$ | $1+2^r(2^r+1)^3$ | Conditional on Korshunov's slice theorem |

The [six review items](docs/BAND_REVIEW.md) cover the new definitions and
theorem statements, including the exact counting hypothesis.

## Linear ceiling for every access structure

For every proper monotone access structure on $N$ participants and every
integer $r\ge2$, put

```math
c_r=\binom{r-2}{\lfloor(r-2)/2\rfloor}.
```

There is **one fixed normalized formal entropy table** satisfying all Shannon
and access constraints, every valid homogeneous information inequality on at
most $r$ groups, and all the corresponding rank inequalities over every
prescribed field. Every physical singleton has exactly the value

```math
1+c_r(N-1).
```

Consequently both the information relaxation and its rank-strengthened
version have infimum at most this value. For $r=6$, the ceiling is **$6N-5$**.

Arity counts groups: groups may be arbitrarily large, overlapping, repeated,
empty or secret-containing. Information validity is defined for countable
alphabets with finite full-joint entropy. The same table works before all
fields, inequalities and groupings are chosen.

This is a limitation on the specified lower-bound method. The local models
for different groupings may differ; a global secret-sharing scheme with
these share sizes is not constructed.

## Constant ceiling on a band

Suppose every coalition smaller than $\ell$ is private and every coalition
larger than $u$ is authorised, with $1\le\ell\le u\le N$. The [band witness](BoundedArity/Band/Endpoints.lean#L31)
gives the second bound above with $w=u-\ell$. This holds for both finite
and countable validity, including prescribed-field rank constraints.

The [finite counting comparison](BoundedArity/Band/Simultaneous.lean#L54)
shows that at every $N\ge4$, the fraction of proper labelled structures
satisfying the third bound for **all** arities $r\ge3$ and all fields is
at least the fraction of monotone Boolean functions in the central slice.
[Passing to the limit](BoundedArity/Band/Simultaneous.lean#L66) uses the
explicit assumption that this latter fraction tends to one. The proof of
that enumeration theorem is external.

## Find the mathematics

| Question | Where to read |
| --- | --- |
| What are the definitions, normalization and allowed inequalities? | [Definitions](docs/REVIEW_GUIDE.md#definitions) |
| Exactly which principal results are proved? | [Linear results R1–R6](docs/REVIEW_GUIDE.md#result-catalogue) and [band results R7–R10](docs/BAND_REVIEW.md) |
| What is the explicit witness? | [The full table](docs/REVIEW_GUIDE.md#the-explicit-witness) |
| Which choices are fixed, and which local models may vary? | [Quantifier order](docs/REVIEW_GUIDE.md#quantifier-order-and-local-models) |
| What are the assumptions and verification records? | [Assumptions and verification](docs/REVIEW_GUIDE.md#assumptions-and-verification) |
| What is outside the current formalisation? | [Scope](docs/REVIEW_GUIDE.md#scope-of-this-checkpoint) |

Both guides link to Lean declarations so that readers can check the
mathematical meaning without following the proof implementation.

## Verification and review status

The original mathematical specification was approved by Christopher
Williamson on **24 November 2026**. The source records distinguish that
review from later assistant comparisons and machine verification.
No independent external mathematical review is recorded.

The [December foundation checks](verification/foundation_2026_12_07/STATUS.md)
cover R1–R6. The [constant-ceiling verification record](verification/band_2026_12_20/STATUS.md)
covers the integrated project. **Human review of R7–R10 is pending.**
The original approval applies only to its recorded scope.

The [November release receipt](verification/RELEASE_CHECK.txt) and
[review history](REVIEW_STATUS.json) remain available as dated records.
[AI_ASSISTANCE.md](AI_ASSISTANCE.md) describes authorship, assistance and
the scope of human review. Documentation changes do not themselves constitute
a new mathematical approval.

### Reproduce the checks

With the [Lean toolchain manager](https://lean-lang.org/install/) installed,
run these commands at the repository root:

```sh
lake exe cache get
bash scripts/verify.sh --fresh-build
```

The first command retrieves compiled dependencies at their committed
versions. The second rebuilds this project's sources with warnings treated
as failures, prints the selected theorem statements and axiom dependencies,
enforces an axiom allowlist for **every declaration defined in the proof
modules**, and replays the compiled logical declarations and imports through
Lean's kernel.

The permitted foundational axioms are `propext`, `Classical.choice` and
`Quot.sound`. The automated audit checks transitive dependencies and rejects
proof placeholders and unexpected axioms. [AxiomAudit.lean](AxiomAudit.lean) prints the selected
statements. [BandAudit.lean](BandAudit.lean) also checks that the import
graph contains every Band source module and audits its theorem declarations.

`--fresh-build` clears this project's build output while retaining dependency
caches. Logs are written to `.verification/`. The script exits unsuccessfully
if any required stage fails.

**Kernel replay uses the same Lean kernel implementation.** It starts from
an empty checking environment and checks stored proof objects and their
imports without rerunning the tactics. It is an additional check of the
stored dependency chain, not a separately implemented logic checker.
See [Lean's validation guide](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/).

The [GitHub Actions workflow](.github/workflows/verify.yml) runs verification
on pushes, pull requests and manual requests. Inspect the result for the
exact commit you are reviewing; the presence of the workflow is not evidence
that a particular run passed.

## Versions and maintenance

- Package version: `0.8.1`.
- Lean: `leanprover/lean4:v4.36.0`.
- mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Other dependency revisions: [lake-manifest.json](lake-manifest.json).
- License: [Apache License 2.0](LICENSE).
- Citation metadata: [CITATION.cff](CITATION.cff); identify the commit used.

The [repository workflow](docs/GITHUB_SETUP.md) explains cloning, verification
and contributing to the existing public repository.

The normal reading route is **README → definitions and results → optional
proofs**. When adding a result, extend the same catalogue with its mathematical
statement, all hypotheses, existing or new Lean declarations, and the
verification evidence for the resulting revision. Record human review
separately. Keep established definitions and declaration names stable where
possible so results can reuse them.

## Relationship to earlier work

The following comparison concerns the universal linear ceiling.

| Earlier result | Ceiling on the maximum-share lower bound certifiable by the stated constraints |
| --- | --- |
| Csirmaz, Shannon constraints | Linear in $N$ |
| Beimel–Orlov, all four- and five-variable rank/information inequalities | Linear in $N$; also treats specified higher-arity families |
| Martín–Padró–Yang, all fixed-arity rank/information inequalities | $\sum_{i=0}^{r-2}\binom{N-1}{i}=O_r(N^{r-2})$ |
| This formalization, every fixed arity $r$ | $1+c_r(N-1)=O_r(N)$ |

The earlier literature already permits groups of original indices and uses
local representations. Those features by themselves are not the novelty.
The improvement is retaining a linear objective for every fixed arity,
including six and above, while satisfying all the stated constraints together.

References:

1. László Csirmaz, *The Size of a Share Must Be Large*, Journal of Cryptology
   10 (1997), 223–231, Theorem 3.5.
   [Paper](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/sizelarge.pdf).
2. Amos Beimel and Ilan Orlov, *Secret Sharing and Non-Shannon Information
   Inequalities*, IEEE Transactions on Information Theory 57(9) (2011),
   5634–5649. Preliminary version: TCC 2009.
   [Publication record](https://cris.bgu.ac.il/en/publications/secret-sharing-and-non-shannon-information-inequalities-2/).
3. Sebastià Martín, Carles Padró, and An Yang, *Secret Sharing, Rank
   Inequalities, and Information Inequalities*, IEEE Transactions on
   Information Theory 62(1) (2016), 599–609, Theorem 6.2.
   [Final manuscript](https://eprint.iacr.org/2013/082).

The sum in the table is the final Martín–Padró–Yang bound. Its October 2014
[earlier draft](https://web.mat.upc.edu/carles.padro/papers/ssriii.pdf), Theorem
5.2, instead states $\binom{N+r-3}{r-2}$; both have the same polynomial order.
A targeted literature check supports the comparison above, but is not an
exhaustive certification of historical priority.

Useful discussion questions include what growing arity can achieve, which
auxiliary-variable compatibility constraints go beyond this relaxation, and
whether the coefficient $c_r$ can be improved. The ceiling still permits
better constants and better bounds for particular access structures.
