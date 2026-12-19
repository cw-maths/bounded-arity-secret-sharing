# Definitions and results

This is the mathematical entry point to the repository. It states the
definitions and principal results in ordinary notation; reading Lean or the
proof implementation is optional. Source links identify the corresponding
declarations. Every declaration named below is in the namespace
`BoundedArity` unless otherwise indicated.

**Two results.** For every proper access structure there is a linear
ceiling at each fixed arity. For structures on a band of bounded width,
the ceiling is constant at each fixed arity. The almost-all corollary
uses an explicit counting hypothesis. See [R7–R10 and the six review items](BAND_REVIEW.md).

**Review status.** Christopher Williamson approved the original specification
on 24 November 2026. The band results await review.
[Review history](../REVIEW_STATUS.json)

## Reading routes

- **See the result first:** read the [statement at a glance](#statement-at-a-glance),
  then the [result catalogue](#result-catalogue).
- **Audit the meaning:** read the [definitions](#definitions),
  [explicit witness](#the-explicit-witness) and
  [quantifier order](#quantifier-order-and-local-models).
- **Check the evidence:** read [assumptions and verification](#assumptions-and-verification).
- **Inspect a proof:** follow a declaration link in the catalogue. The
  [proof orientation](#proof-orientation) is optional.

## Statement at a glance

Let $P$ be a finite participant set, $N=|P|$, and let $\Gamma$ be a proper
monotone access structure on $P$. Fix an integer $r\ge2$.

**Meaning of the two relaxation values.** $\mathcal R_r(\Gamma)$ is the
infimum of the maximum participant singleton value over formal entropy
tables with secret value one, satisfying the Shannon/access conditions and
all valid homogeneous information inequalities on **at most $r$ groups**.
$\mathcal R_{r,K}(\Gamma)$ is the same minimization with all corresponding
linear-rank inequalities over a chosen field $K$ added as constraints.
Both infima are over tables; the first involves no choice of field.
The [full definitions below](#feasible-tables-and-objectives) specify the
feasible sets and objective entirely in mathematical notation.

Put

```math
c_r=\binom{r-2}{\lfloor(r-2)/2\rfloor},
\qquad
L_r(N)=1+c_r(N-1).
```

There is **one explicitly defined normalized formal entropy table**
$F_{\Gamma,r}$ on the participant and secret indices such that:

1. It satisfies all whole-table monotonicity and submodularity conditions.
2. It satisfies every privacy and reconstruction equation for $\Gamma$.
3. It satisfies every homogeneous information inequality valid for countable
   alphabets with finite full-joint entropy, applied to every choice of at
   most $r$ groups.
4. It also satisfies every homogeneous linear-rank inequality over every
   prescribed field, applied to those same allowed groupings.
5. Every participant singleton has exactly the value $L_r(N)$.

The table is fixed before the field, inequalities or groups are chosen.
Consequently,

```math
0\le\mathcal R_r(\Gamma)
\le\mathcal R_{r,K}(\Gamma)
\le L_r(N)
\quad\text{for every field }K.
```

In particular, $c_6=6$, so both upper bounds are $6N-5$.

The displayed upper bound is a ceiling on what these constraints can
certify as a lower bound. A single global secret-sharing distribution
realizing this table is not supplied.

**Source:** [`barrier_checkpoint` and `barrier_exists_witness`](../BoundedArity/Barrier.lean#L86);
[`relaxation_ceiling`, `rank_relaxation_ceiling` and the objective comparisons](../BoundedArity/RelaxationCeiling.lean#L147).

## Definitions

### Participants and access

A coalition is a subset of a finite participant set $P$. An access structure
$\Gamma\subseteq2^P$ is **proper and monotone** when

```math
\varnothing\notin\Gamma,\qquad P\in\Gamma,\qquad
A\subseteq B,\ A\in\Gamma\ \Longrightarrow\ B\in\Gamma.
```

Coalitions in $\Gamma$ are authorized; the others are unauthorized or
private. Properness implies $P\ne\varnothing$, since otherwise the empty and
full coalitions coincide. In particular, $N\ge1$ throughout the main results.

Adjoin a distinct secret index $d$ and write $`E=P\cup\{d\}`$. The secret index
is not an additional participant counted in $N$.

**Source:** [`AccessStructure`](../BoundedArity/Interpolation.lean#L28);
[`AccessStructure.nonempty_participants`](../BoundedArity/RelaxationCeiling.lean#L22).

### Formal table and Shannon conditions

A **formal entropy table** is a real set function $F:2^E\to\mathbb R$.
This name does not assume the existence of a joint distribution having those
entropies.

The whole-table polymatroid conditions are

```math
F(\varnothing)=0,
```

```math
A\subseteq B\ \Longrightarrow\ F(A)\le F(B),
```

```math
F(A\cup B)+F(A\cap B)\le F(A)+F(B)
\qquad(A,B\subseteq E).
```

These constraints include sets containing the secret. Nonnegativity of every
entry follows from normalization and monotonicity.

**Source:** [`IsPolymatroid`](../BoundedArity/FormalTable.lean#L293);
[`IsPolymatroid.nonneg`](../BoundedArity/RelaxationCeiling.lean#L50).

### Secret normalization and access equations

The secret has normalized value one:

```math
F(\{d\})=1.
```

For every physical coalition $A\subseteq P$,

```math
F(A\cup\{d\})=F(A)+\mathbf1_{A\notin\Gamma}.
```

Thus adding the secret changes the value by zero for an authorized
coalition and by one for an unauthorized coalition. In entropy notation
these are the equations for perfect reconstruction and perfect privacy,
measured in units of secret entropy.

This is the meaning of the constraints defining the formal relaxation.
The [scope section](#scope-of-this-checkpoint) records the separate status
of a general theorem translating actual schemes into this interface.

**Source:** [`HasNormalizedAccess` and `unauthorizedBit`](../BoundedArity/FormalTable.lean#L299).

### Joint laws and valid information inequalities

For a finite label set $`[k]=\{0,\ldots,k-1\}`$, choose countable alphabets
$\mathcal A_j$ and **one joint probability law** for
$(Y_j)_{j\in[k]}$. Require the entropy of the full tuple to be finite.
Every marginal entropy is then finite, as proved in the project.

Entropy is measured in bits:

```math
H(Y_I)=-\sum_y\Pr[Y_I=y]\log_2\Pr[Y_I=y],
\qquad I\subseteq[k],
```

with the zero-probability contribution taken to be zero. Every entry comes
from a marginal of the same law. The alphabets are quantified over, rather
than fixed once for all laws.

A homogeneous information inequality has arbitrary real coefficients
$(a_I)_{I\subseteq[k]}$ and the form

```math
\sum_{I\subseteq[k]} a_I H(Y_I)\ge0.
```

It is **valid**, for this repository, if it holds for every joint law just
described. Homogeneity means there is no independent constant term; a
coefficient of $H(Y_\varnothing)=0$ is allowed.

The validity domain is **countable alphabets with finite full-joint entropy**.
The local witnesses constructed by the proof have finite alphabets, which
are included in that domain.

**Source:** [`DiscreteJointLaw`, `DiscreteJointLaw.FiniteJointEntropy`,
`DiscreteJointLaw.jointEntropy`,
`IsDiscreteEntropyTable` and `IsFiniteEntropyTable`](../BoundedArity/DiscreteJointLaw.lean#L23);
[entropy definitions](../BoundedArity/DiscreteEntropy.lean);
[`inequalityValue` and `ValidInformation`](../BoundedArity/InformationInequalities.lean#L26).

### Groups and arity

Choose any $k$ groups $A_j\subseteq E$. Their projection of $F$ is the
set function on label subsets

```math
F_A(I)=F\left(\bigcup_{j\in I} A_j\right),
\qquad I\subseteq[k].
```

A valid inequality with coefficients $a_I$ is applied to this projection
by requiring

```math
\sum_{I\subseteq[k]}a_I F_A(I)\ge0.
```

**Arity counts groups.** It does not bound the number of participants in a
group. Groups may overlap, repeat, be empty or contain the secret. Their union
need not cover all participants. All $k\le r$ are tested, including $k=0,1$.

For example, a two-group test may choose
$`A_0=\{p_1,p_2,d\}`$ and $`A_1=\{p_2,p_3\}`$. Its joint entry is
$`F(\{p_1,p_2,p_3,d\})`$; the shared index $p_2$ occurs once in the union.

**Source:** [`groupProjection`](../BoundedArity/GroupModel.lean#L94);
[`FeasibleAtArity`](../BoundedArity/Barrier.lean#L24).
[`ArityRestriction.lean`](../BoundedArity/ArityRestriction.lean) proves the
padding and restriction facts for smaller arities.

### Rank tables and rank inequalities

Fix a field $K$. A $K$-linear rank table on $[k]$ is obtained from subspaces
$W_j$ of **one finite-dimensional ambient space** over $K$:

```math
g(I)=\dim_K\left(\sum_{j\in I}W_j\right)
\qquad(I\subseteq[k]).
```

One collection of subspaces realizes all entries simultaneously. A
homogeneous $K$-rank inequality is valid if

```math
\sum_{I\subseteq[k]} a_I g(I)\ge0
```

for every such rank table, again with arbitrary real coefficients. Rank
constraints apply these inequalities to $F_A$ for every allowed grouping.

The field may be finite or infinite and of any characteristic. The same
formal witness will work for every field; its local representations may
depend on the field.

**Source:** [`LinearRankRealizes`](../BoundedArity/LinearRank.lean#L76);
[`ValidRank`](../BoundedArity/InformationInequalities.lean#L35);
[`RankConstraintsAtArity`](../BoundedArity/Barrier.lean#L34).

### Feasible tables and objectives

Let $\mathcal F_r(\Gamma)$ consist of all real tables satisfying:

- the whole-table polymatroid conditions;
- the normalized secret and access equations;
- every valid information inequality on every grouping with $k\le r$.

Let $\mathcal F_{r,K}(\Gamma)$ further require all the corresponding
$K$-rank constraints. These additional constraints are imposed on the same
table as the information constraints. The field $K$ is held fixed while
minimizing over tables; the constraints do not require the entire table to
come from one global linear representation.

For any table $F$, its maximum physical singleton is

```math
M(F)=\max_{p\in P}F(\{p\}).
```

This is an attained maximum because $P$ is finite and nonempty. Define

```math
\mathcal R_r(\Gamma)=\inf_{F\in\mathcal F_r(\Gamma)}M(F),
\qquad
\mathcal R_{r,K}(\Gamma)=\inf_{F\in\mathcal F_{r,K}(\Gamma)}M(F).
```

For the stated range $r\ge2$, the project proves that both feasible sets are
nonempty and their objective values are bounded below by zero. Thus these
are genuine real infima. Adding rank constraints can only shrink the feasible set,
so $\mathcal R_r(\Gamma)\le\mathcal R_{r,K}(\Gamma)$ for every field $K$.

The definition of $\mathcal R_r$ removes the rank constraints altogether;
it is **not a minimization over fields**. The definitions do not identify
$\mathcal R_r(\Gamma)$ with $\inf_K\mathcal R_{r,K}(\Gamma)$, and the
repository makes no claim of such an equality. In Lean the two separately
defined values are named `relaxationValue` and `rankRelaxationValue`.

The proof supplies a feasible table with maximum $L_r(N)$. It does not
assert that this table minimizes the objective, or that either infimum is
attained. Attainment of the **finite singleton maximum** and attainment of
the **relaxation infimum** are different assertions.

**Source:** [`FeasibleAtArity` and `RankFeasibleAtArity`](../BoundedArity/Barrier.lean#L24);
[`maxShare`, `FeasibleShareValues`, `RankFeasibleShareValues`,
`relaxationValue` and `rankRelaxationValue`](../BoundedArity/RelaxationCeiling.lean#L29).

## The explicit witness

The witness is specified on every subset of $E$ before any inequality is
selected. For a physical coalition $U\subseteq P$, let

```math
q(U)=
\left|\{e\subseteq P:\ |e|=2,\ e\cap U\ne\varnothing\}\right|.
```

Thus $q(U)$ counts unordered pairs of distinct participants that meet $U$.
For a natural number $b$, set

```math
h_b(U)=|U|+bq(U),
```

and define the full table by

```math
F_b(X)=h_b(X\cap P)+
\mathbf1_{d\in X}\mathbf1_{X\cap P\notin\Gamma},
\qquad X\subseteq E.
```

The coefficient in the main result is $b=c_r$. We write
$F_{\Gamma,r}=F_{c_r}$.

For a singleton $`\{p\}`$, exactly $N-1$ pairs meet it, so the source proves

```math
F_b(\{p\})=1+b(N-1).
```

It also proves $F_b(\varnothing)=0$, $`F_b(\{d\})=1`$ and the access equations.
For $b\ge1$, it proves the whole-table polymatroid conditions.
The stronger bounded-arity local representation results use $b=c_r$ and
$r\ge2$.

**Definitions:** [`pairsMeeting` and `pairCoverage`](../BoundedArity/PairCoverage.lean#L28);
[`physicalTable` and `formalTable`](../BoundedArity/FormalTable.lean#L80);
[`arityConstant`](../BoundedArity/Checkpoint3.lean#L22).

**Checked assertions:** [`formalTable_checkpoint`](../BoundedArity/Checkpoint3.lean#L52);
[`formalTable_maxShare`](../BoundedArity/RelaxationCeiling.lean#L63).

## Result catalogue

R1–R6 concern every proper monotone access structure. R7–R10 cover
the constant ceiling and related statements. The [verification section](#assumptions-and-verification)
distinguishes machine checking from human specification review.

The principal numerical conclusions are [R2](#r2-information-relaxation-ceiling)
and [R3](#r3-rank-strengthened-ceiling-and-comparison), with the six-group
case in [R6](#r6-six-group-numerical-specializations). R1 states their common
witness; R4 and R5 give its exact local rank and entropy models. The table
after R6 lists auxiliary lemmas used to interpret these results.

The common hypotheses for R1–R5 are: $P$ finite, $\Gamma$ proper and monotone,
and $r\ge2$. These are the only mathematical inputs to the headline
information ceiling. A field $K$ is an additional arbitrary parameter in
the rank results.

### R1. One table satisfies all the constraints

For every such $\Gamma,r$, the explicit $F_{\Gamma,r}$ belongs to
$\mathcal F_r(\Gamma)$ and to $\mathcal F_{r,K}(\Gamma)$ for every field $K$,
with

```math
F_{\Gamma,r}(\{p\})=L_r(N)\quad(p\in P),
\qquad M(F_{\Gamma,r})=L_r(N).
```

The existential form chooses the table before all the fields and tests.

**Declarations:** [`barrier_checkpoint`, `barrier_exists_witness`](../BoundedArity/Barrier.lean#L86);
[`formalTable_maxShare`](../BoundedArity/RelaxationCeiling.lean#L63).

### R2. Information-relaxation ceiling

```math
\mathcal R_r(\Gamma)\le1+c_r(N-1).
```

For fixed $r$, the bound is linear in $N$. Its coefficient depends on $r$;
there is no claim of a uniform constant coefficient as $r$ grows.

**Declaration:** [`relaxation_ceiling`](../BoundedArity/RelaxationCeiling.lean#L147).

### R3. Rank-strengthened ceiling and comparison

For every field $K$,

```math
0\le\mathcal R_r(\Gamma)
\le\mathcal R_{r,K}(\Gamma)
\le1+c_r(N-1).
```

The rank result adds constraints to the information relaxation.
It uses the same explicit table as R1.

**Declarations:** [`rank_relaxation_ceiling`,
`relaxationValue_le_rankRelaxationValue`,
`relaxationValue_nonneg` and `rankRelaxationValue_nonneg`](../BoundedArity/RelaxationCeiling.lean#L154).

### R4. Exact local rank representations

For every $k\le r$, every grouping $A_j\subseteq E$, and every field $K$,
there are a finite-dimensional $K$-space and subspaces $W_j$ such that

```math
F_{\Gamma,r}\left(\bigcup_{j\in I}A_j\right)
=\dim_K\left(\sum_{j\in I}W_j\right)
\quad\text{for every }I\subseteq[k].
```

These are exact ranks, with no scale factor or field-size restriction.
One representation works for all $I$ in the chosen test.

**Declaration:** [`localRepresentability_le_arity_checkpoint`](../BoundedArity/ArityRestriction.lean#L78).

**Where the field-size refinement enters.** The earlier polynomial-evaluation
construction gives the same coefficient $c_r$ over sufficiently large finite
fields (a sufficient size is $\lvert K\rvert\ge2^r-1$) and over infinite fields.
The pair-difference construction used in this checkpoint gives the same
ranks over **every field**, including $\mathbb F_2$, without scaling.
That strengthening is already included in R3–R5: there is no field-dependent
factor in $L_r(N)$. Over $\mathbb F_2$, rank equals the constructed entropy in
bits exactly, which gives R5. This refinement extends the field coverage
while retaining the displayed coefficient; it does not introduce a second
numerical ceiling.

**Construction sources:** [`localRepresentability_finiteField_checkpoint`](../BoundedArity/LocalRepresentation.lean#L124),
[`oneClause_exact_checkpoint`](../BoundedArity/OneClauseExact.lean#L191),
[`localRepresentability_arity_checkpoint`](../BoundedArity/ExactLocalRepresentation.lean#L64),
and [`binary_rank_entropy_checkpoint`](../BoundedArity/RankEntropy.lean#L86).

### R5. Exact local entropy representations

For every $k\le r$ and grouping $A_j\subseteq E$, there is one
finite-valued joint law $(Y_j)_{j\in[k]}$ such that

```math
F_{\Gamma,r}\left(\bigcup_{j\in I}A_j\right)
=H(Y_I)
\quad\text{for every }I\subseteq[k],
```

with entropy in bits. The construction uses the binary-field instance of
the local rank representation.

**Declaration:** [`localEntropy_le_arity_checkpoint`](../BoundedArity/ArityRestriction.lean#L90).

### R6. Six-group numerical specializations

For every proper monotone access structure on $N$ participants, and every
field $K$,

```math
\mathcal R_6(\Gamma)\le6N-5,
\qquad
\mathcal R_{6,K}(\Gamma)\le6N-5.
```

**Declarations:** [`relaxation_ceiling_six`,
`rank_relaxation_ceiling_six` and `six_arity_bound_eq`](../BoundedArity/RelaxationCeiling.lean#L182);
[`arityConstant_six`](../BoundedArity/Checkpoint3.lean#L31).

### Supporting lemmas used by R1–R6

The main results are R1–R6 above; the headline numerical ceilings are
[R2](#r2-information-relaxation-ceiling),
[R3](#r3-rank-strengthened-ceiling-and-comparison) and
[R6](#r6-six-group-numerical-specializations).
This table lists only auxiliary facts about the objective and witness that
justify their interpretation.

| Assertion | Declaration and source |
| --- | --- |
| Properness gives a participant. | [`AccessStructure.nonempty_participants`](../BoundedArity/RelaxationCeiling.lean#L22) |
| The singleton maximum is attained. | [`maxShare_attained`](../BoundedArity/RelaxationCeiling.lean#L33) |
| A pointwise singleton bound is equivalent to a bound on that maximum. | [`maxShareAtMost_iff`](../BoundedArity/RelaxationCeiling.lean#L38) |
| The feasible objective sets are nonempty for $r\ge2$. | [`feasibleShareValues_nonempty` and `rankFeasibleShareValues_nonempty`](../BoundedArity/RelaxationCeiling.lean#L121) |
| Their values are bounded below by zero. | [`feasibleShareValues_bddBelow` and `rankFeasibleShareValues_bddBelow`](../BoundedArity/RelaxationCeiling.lean#L89) |
| $F_b$ satisfies the whole-table and access conditions for $b\ge1$. | [`formalTable_checkpoint`](../BoundedArity/Checkpoint3.lean#L52) |

### R7–R10. Constant ceilings and local one-bit models

| Result | Statement | Definitions and theorem types |
| --- | --- | --- |
| R7 | A band of width $w$ gives the ceiling $1+2^r(2^r+1)^w$ for $r\ge3$ | [Band and objective](BAND_REVIEW.md#v1) |
| R8 | The same table works for finite and countable information validity and every field's rank inequalities | [Witness and validity](BAND_REVIEW.md#v3) |
| R9 | For $N\ge4$ the fraction satisfying the width-three bound for all $r\ge3$ and all fields dominates the central slice fraction. The limit uses Korshunov's theorem as a hypothesis. | [Population and conditional theorem](BAND_REVIEW.md#v5) |
| R10 | Scaling the physical part by $r+1$ gives an exact one-bit local model for each test | [One-bit statement](BAND_REVIEW.md#v6) |

## Quantifier order and local models

Fix a finite participant set $P$, and let $\Gamma$ range over proper
monotone access structures on $P$. Expanding the phrase **at most $r$ groups**,
the witness theorem has the following order:

```math
\begin{gathered}
\forall\Gamma\ \forall r\ge2\ \exists F:\\[4pt]
\left\{
\begin{aligned}
F\in\mathcal F_s(\Gamma)
&\quad\text{for every }s\in\{0,\ldots,r\},\\
F\in\mathcal F_{s,K}(\Gamma)
&\quad\text{for every }s\in\{0,\ldots,r\}\text{ and every field }K,\\
F(\{p\})=L_r(N)
&\quad\text{for every }p\in P.
\end{aligned}
\right.
\end{gathered}
```

Each original feasibility predicate already quantifies over every number
of groups $k\le r$, as well as all the allowed inequalities and groupings.
The display exposes that existing quantifier: the table chosen for $r$
passes every smaller-arity test too, including arities zero and one.

The order $\forall r\,\exists F$ allows the chosen table to depend on the
maximum arity we want to cover. Once chosen, it stays fixed as the smaller
arity, field, inequality and grouping vary. Testing it at a smaller arity
does not replace its coefficient $c_r$ by $c_s$. The theorem
can separately supply a different table when a smaller maximum arity is
specified; it does not assert that one table with the displayed bound
works for all arities simultaneously.

For a local rank realization, the order is

```math
\forall K\ \forall k\le r\ \forall(A_j)_{j\in[k]}\
\exists\text{ one representation }(W_j)_{j\in[k]}\
\forall I\subseteq[k],\quad
F_{\Gamma,r}\left(\bigcup_{j\in I}A_j\right)
=\dim_K\left(\sum_{j\in I}W_j\right).
```

The entropy version likewise provides one common joint law for every entry
of a chosen grouping. A different grouping may have a different model.
The theorem does not claim those models arise as marginals of one common
law on all participant and secret indices.

This distinction explains the method ceiling. Every lower bound derived
from the specified constraints must hold at the fixed feasible table.
Its maximum singleton value therefore caps what those constraints can
certify, even though the table is not asserted to come from a global scheme.

## Assumptions and verification

### Mathematical assumptions

The main inputs are explicitly stated in the definitions and R1–R6:
finiteness of the participant set, proper monotone access, the arity range,
and an arbitrary field where rank constraints are considered.

Information validity quantifies over the stated class of laws. This is a
definition of which inequalities are tested, rather than an assumption
that some unspecified family of inequalities is valid.

R1–R8, the finite comparison in R9 and R10 need no external counting
theorem. The limiting statements in R9 require [the central slice
concentration hypothesis](BAND_REVIEW.md#v5). The axiom audit checks the
implication and does not supply its premise.

### Foundational axioms

The automatic verification gate permits exactly these Lean foundational
dependencies:

| Axiom | Meaning for this project |
| --- | --- |
| `propext` | Equivalent propositions may be identified. |
| `Classical.choice` | Classical choice is available. |
| `Quot.sound` | Equivalent representatives have equal images in a quotient. |

A declaration may use a subset of this allowlist. The gate examines
transitive dependencies of every declaration defined in the project's
proof modules, including private and generated declarations. Proof
placeholders such as `sorry` introduce a forbidden dependency and are
rejected.

Axiom dependencies and mathematical hypotheses are different things.
A conditional theorem can use only these standard axioms while taking a
substantial unproved proposition as an explicit argument. Inspect its
statement as well as its axiom report.

### What the records establish

| Evidence | What is recorded |
| --- | --- |
| Human specification review | Christopher Williamson approved all sections marked VERIFY in the original 35-page packet, with the recorded clarifications, on 24 November 2026. |
| Implementation correspondence | Assistant comparisons connected the completed interfaces to that approved specification. These are not additional human approvals. |
| Recorded release verification | The 25 November run reports a warning-free source build, readable statement/axiom audit, automatic audit of 691 project declarations, and fresh-environment kernel replay. |
| Independent external mathematical review | None is recorded. |

Sources: [`REVIEW_STATUS.json`](../REVIEW_STATUS.json),
[`AI_ASSISTANCE.md`](../AI_ASSISTANCE.md),
[release receipt](../verification/RELEASE_CHECK.txt),
[checked source hashes](../verification/release_sources.json).

Historical receipts describe the versions they checked. See
[the foundation review receipt](../verification/foundation_2026_12_07/STATUS.md)
and [the integrated band checks](../verification/band_2026_12_20/STATUS.md).
A committed workflow is a checking recipe; inspect a run's result for the
specific commit when relying on hosted CI.

### Reproduce the checks

From the repository root, with the Lean toolchain manager installed:

```sh
lake exe cache get
bash scripts/verify.sh --fresh-build
```

The first command retrieves the pinned dependency cache. The second rebuilds
the project's proof sources with warnings treated as failures, runs the
readable theorem audit, enforces the project-wide axiom allowlist and
replays the imported logical declarations in a fresh environment. Current
run output is written to `.verification/`.

The replay uses **the same Lean kernel implementation** as compilation.
It checks stored proof objects and their imports again without rerunning
the proof-producing tactics. It is not an independently implemented
logic checker.

A successful check establishes the formal propositions. Human mathematical
review establishes whether the definitions and propositions express the
intended claims.

## Scope of this checkpoint

The catalogue concerns the specified information and rank relaxations.
The project includes the entropy constructions that verify its local
witnesses. It does not yet supply a separate bundled definition of an
arbitrary perfect secret-sharing scheme together with a general theorem
mapping every such scheme into the normalized relaxation.

The following are outside this checkpoint:

- A global secret-sharing distribution realizing the witness with the
  displayed share sizes.
- Equality of the relaxation optimum with the displayed ceiling.
- Arbitrary auxiliary-variable extension systems.
- The separate common-conditioning extension with the same coefficient.
- A Lean proof of the counting premise used by the almost-all result.
- The new linear Shannon lower bound and the sharper universal Shannon ceiling.

Those boundaries do not weaken the stated R1–R6 propositions. They identify
which mathematical questions are represented by the present interface.

## Proof orientation

The following route explains how the existing implementation establishes the
results. Reading these construction lemmas is optional for statement review.

| Stage | Mathematical role | Source entry point |
| --- | --- | --- |
| Interpolation | A clause rule on the occurring group-membership types reproduces authorization for every queried union. | [`interpolation`](../BoundedArity/Interpolation.lean#L211) |
| Pair bound | A pair of distinct nonempty occurring types belongs to at most $c_r$ clauses. | [`pair_codegree_le`](../BoundedArity/PairCodegree.lean#L152) |
| Whole-table check | The pair-coverage table satisfies the Shannon/access constraints and has the stated singleton values. | [`formalTable_checkpoint`](../BoundedArity/Checkpoint3.lean#L52) |
| Local rank construction | Clause constructions, independent coordinate blocks and grouping give exact local models over every field. | [`localRepresentability_arity_checkpoint`](../BoundedArity/ExactLocalRepresentation.lean#L64) |
| Entropy construction | Finite-field rank models give entropy models with the factor $\log_2\lvert K\rvert$; over the binary field that factor is one. | [`rank_entropy_checkpoint` and `binary_rank_entropy_checkpoint`](../BoundedArity/RankEntropy.lean#L28) |
| Smaller tests | Empty-group padding restricts the model to every $k\le r$. | [`ArityRestriction.lean`](../BoundedArity/ArityRestriction.lean) |
| Final conclusion | The fixed table passes every test; its exact maximum yields the two infimum ceilings. | [`Barrier.lean`](../BoundedArity/Barrier.lean) and [`RelaxationCeiling.lean`](../BoundedArity/RelaxationCeiling.lean) |

The finite-field entropy construction is used for the information tests.
The rank strengthening over arbitrary fields follows from the separate
exact rank representations over those fields.

## Optional Lean reading key

A theorem declaration's statement ends before `:=`; what follows is its
proof. For a `def` declaration, the expression after `:=` defines the object.
Hypotheses may appear in the argument list or come from the enclosing
section. This guide spells out those mathematical hypotheses.

| Lean notation | Mathematical reading here |
| --- | --- |
| `P : Type*`, `[Fintype P]` | A finite participant set. |
| `[DecidableEq P]` | A way to decide equality for finite-set operations; classical Lean can supply it. |
| `Γ : AccessStructure P` | A proper monotone access structure on $P$. |
| `Option P`, `none`, `some p` | The full index set, secret index and participant index. |
| `Finset P`, `Fin k` | A finite coalition and a $k$-element label set. |
| `∀`, `∃`, `∧`, `→` | For all, there exists, and, implies. |
| `hr : 2 ≤ r` | The hypothesis $r\ge2$. |
| `(x : ℝ)` | Interpret a natural-number value as a real number. |
| `noncomputable` | The definition may use classical choice; it is not a claim that a proof is unchecked. |

The module names organize the proof dependencies. They do not impose a
reading order on the mathematics above.
