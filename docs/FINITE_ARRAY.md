# The finite two-branch obstruction

[Physical share goals](UNIVERSAL_CLIQUE.md) · [Proof by merging histories](MERGED_HISTORIES.md) · [Lean statements](../UniversalClique/FiniteArray.lean)

**Lean proves the finite part of Lemma 1.** The main statement on this page concerns a family of probability distributions on arrays. To deduce the proposed lower bound on physical shares we still have to construct suitable arrays from a bounded-cost universal setup. [Transfer.lean](../UniversalClique/Transfer.lean) states a sufficient construction.

## The result in one paragraph

For a fixed constant $C\ge 0$, take enough sites. Start from the reference distribution $P$ below and change it in two ways, to $Q_0$ and $Q_1$. Suppose every site individually sees the same distribution in both branches and each pair can tell the branches apart with certainty. Then

$$
D(Q_0\Vert P)+D(Q_1\Vert P)> Cm.
$$

Here $m$ is the number of sites and $D$ is relative entropy in nats. The threshold for $m$ is independent of every alphabet, kernel and decoder. This is [exact_obstruction](../UniversalClique/FiniteArray.lean). The divergence is superlinear in the **array size**. The paper's physical share claim involves a different size and a different cost.

## Three things to review

### 1. The reference law

Read [Kernels, draw and law](../UniversalClique/ArrayLaw.lean). Site $i$ draws a vertex $V_i$ independently according to its own distribution. Given all the vertices, each unordered pair independently draws

$$
(A_{ij}, A_{ji}, L_{ij}) \sim K_{ij}(V_i,V_j).
$$

The marginal distribution of the first arm may depend on $V_i$ alone, and the second on $V_j$ alone. Check the fields **first** and **second**. They place no independence requirement on the two arms of an edge. The joint kernel can use both vertices.

The [sample space](../UniversalClique/ArrayRecords.lean) uses common finite types for vertices, arms and labels. Site $i$ sees $X_i=(V_i,(A_{ij})_j)$, with a fixed dummy in the diagonal slot. Only the upper triangle determines the unordered labels. The auxiliary entries below the diagonal and on it can be fixed constants. A padding argument for different finite types at different sites is outside the formal statement.

### 2. What is visible

[ArrayReading.lean](../UniversalClique/ArrayReading.lean) defines **tests**. A decoder for ordered pair $(i,j)$ reads exactly $X_i,X_j,L_{ij}$. The function may depend on the two indices. Both orders use the same label, and both branches use the same decoder. Perfect decoding means correct output at every atom of positive branch probability. The singleton test compares the two whole site marginals.

The changes of measure need no product structure. For each $s$, Lean explicitly requires $Q_s(z)>0\Rightarrow P(z)>0$. This is essential because the finite real-valued formula for KL uses totalized division and logarithms. Ordinary finite KL already implies this support condition.

### 3. The order of quantifiers and robustness

[finite_obstruction](../UniversalClique/FiniteArray.lean) gives $\varepsilon>0$ and $M$ depending only on $C$. For every $m\ge M$, every choice of finite data with total divergence at most $Cm$ and mean singleton total variation at most $1/4$ has **at least one branch** whose mean decoder error is strictly greater than $\varepsilon$. The [averages](../UniversalClique/GlobalTests.lean) are uniform over sites and ordered distinct pairs respectively. Each error is evaluated under its own branch.

[nearby_obstruction](../UniversalClique/NearbyArray.lean) allows the KL reference $P'$ to differ from the kernel law $P$. It uses singleton tolerance $1/8$. The quantifiers are

$$
\forall C\ge 0\quad \exists \varepsilon>0,\ M\quad
\forall m\ge M\quad \exists \eta>0\quad
\forall \text{ finite data}.
$$

If $\|P'-P\|_{\mathrm{TV}}\le\eta$, the same form of error conclusion holds with divergence measured relative to $P'$. In particular $\eta$ can shrink with $m$. The [change of reference](../UniversalClique/ChangeReference.lean) restricts each branch to the event $P'(z)\le 2P(z)$ and renormalizes. A KL bound controls the discarded mass. [ArrayStability.lean](../UniversalClique/ArrayStability.lean) then controls the change in privacy and error. This proof avoids a continuity assumption on KL.

## How the proof connects

| Mathematical step | What Lean derives |
| --- | --- |
| Reference after revealing a history | [ArrayModel.lean](../UniversalClique/ArrayModel.lean) combines the block inequality, independence of outside arms given a vertex, independent fresh vertices and separate fillings. |
| One history cutoff for both branches | [RecordProfiles.lean](../UniversalClique/RecordProfiles.lean) bounds the history divergence, its mean increment, both arm directions and the pair comparison. [SlotCosts.lean](../UniversalClique/SlotCosts.lean) transfers the estimates to the sampled slots. |
| What the decoder actually sees | [TaggedIdentity.lean](../UniversalClique/TaggedIdentity.lean) identifies the joint law using matching marginals, the shared edge law and conditional means retaining the label. [ArrayRealizes.lean](../UniversalClique/ArrayRealizes.lean) verifies both tests against the same array. |
| Null histories, clipping and merging | [GlobalMean.lean](../UniversalClique/GlobalMean.lean) applies the conditional estimate on positive histories. [GlobalMerge.lean](../UniversalClique/GlobalMerge.lean) supplies the earlier [merged contradiction](MERGED_HISTORIES.md). |

## Open transfer

[FiniteTransfer](../UniversalClique/Transfer.lean) asks for the following implication. Fix the setup budget $C$. Choose a finite array budget $D$ depending only on $C$. For any fixed $m\ge2$ and positive error and reference tolerances, a sufficiently large setup implementing every target clique at budget $C$ should yield a finite approximation on $m$ sites. The required number of keys can depend on $m$ and both tolerances.

Lean proves **no_approximation** and the implication from **FiniteTransfer** to **CliqueObstruction**, hence to both physical goals. The proof of **FiniteTransfer** remains open. A [finite likelihood approximation](FINITE_SCORES.md) now addresses the role of (6) under explicit finite hypotheses. Controlling the native and activated laws under the same conditioning in Section 2 remains open. The manuscript uses a limit of likelihood scores, replicated observations, real outside keys and a final finite approximation. The finite stability estimate above covers the change of reference once the tables exist. It does not construct them from general measurable kernels or from a setup. The optional quantitative rate for Lemma 1 is also outside these statements.
