# A finite obstruction for two histories

[Back to the one-bit review guide](UNIVERSAL_CLIQUE.md)

**Proved in Lean.** For any fixed information budget, a sufficiently large finite experiment cannot meet all the conditions below. This is the contradiction at the end of Section 1, Step 4 of the manuscript. The remaining application must **construct** such an experiment from the original reference law and its two changes of measure. The lower bound for secret sharing still depends on that construction and the transfer from universal clique setups.

## What the experiment tests

Each branch corresponds to one value of the secret. Choose a partition and a history length, then draw the two histories independently given those choices. A history records both the selected sites and their observations. The sites tested afterwards belong to a third pool. Nothing requires the two histories to be possible together under a single law.

At each tested site start from a common reference marginal. Each history changes the density on the arms facing that history. Multiply the two density changes to form the merged marginal. Each branch also supplies a weight in $[0,K]$ for the site. In the intended application the weight is the conditional mean of the clipped likelihood of a full increment, after forgetting the extra labels to the history.

Choose two distinct sites uniformly in order, and draw their joint record under the corresponding merged pair law. The statistic $T$ is the expected product of the four weights, one for each site and branch. Its two estimates must use **the same law of trials**. The pair law can depend on the chosen pair. The two weights at one site are fixed before the other site is chosen.

## What Lean rules out

The exact statement and its predicate are [Merge.eventual_exclusion and Merge.Feasible](../UniversalClique/FiniteExclusion.lean). Here $N$ is the number of sites in the analytic argument, **not the physical participant count**. The tested pool has $n\ge N/4$ sites. All costs here use natural logarithms.

For each $C\ge0$, Lean gives $K>1$, an error tolerance $\varepsilon>0$, and integers $R_0>0,M$. For every $N\ge M$ and **every** cutoff $R_0\le R<2R_0$, no choice of finite alphabets and data can satisfy the following conditions together.

| Condition | Precise meaning |
| --- | --- |
| Merged probability laws | [Experiment.Valid](../UniversalClique/MergeLower.lean) requires normalized history and site laws. Arms at a site are pairwise independent given its vertex. For each distinct pair, [PairLaw.Coupling](../UniversalClique/PairLaw.lean) requires the specified marginals, separate conditional fillings and the independence identities implied by no-signalling. |
| Projected weights | [Raw.Valid](../UniversalClique/Retained.lean) requires normalized full increment laws, absolute continuity and exact marginal identities for the reference and clipped law. [Raw.branch](../UniversalClique/Projection.lean) constructs the projected tilt by conditional expectation. |
| Singleton privacy and information | The two full singleton laws after averaging histories have mean total variation at most $1/4$. Each branch has mean one-site divergence at most $4C$. |
| Decoder and discarded histories | For each secret, [HasComparison](../UniversalClique/MergeUpper.lean) requires a projection of the same trial law onto a context and the arms affected by the discarded history. On its support, the retained branch's weighted failure test factors through this projection. There is one common Boolean decoder. The two projections can differ. |
| Comparison budgets | With the discarded arm updates undone, each weighted failure has expectation at most $e$ below. The joint law of the discarded columns has mean divergence at most $D$ from the product reference. |

The budgets in [Parameters.lean](../UniversalClique/Parameters.lean) are

```math
\begin{aligned}
e &= \varepsilon+\sqrt{4C/R+4C/(N-R)}+2K\sqrt{8C/(N-R)},\\
D &= 8CR/(N-R).
\end{aligned}
```

## How the contradiction works

Let $t$ be a nonnegative lower bound on mean common mass of the two singleton laws after clipping. The [retained-overlap estimate](../UniversalClique/Projection.lean) gives $t=1/2$ when $\log K\ge 8(4C+1)$. The [tradeoff theorem](../UniversalClique/MergeTest.lean) combines both estimates of $T$. With separate budgets for each branch it gives

```math
n t^4 \le 2K^4 + (n-1)K^2
\left(e_0+e_1+K^2\sqrt{D_0/2}+K^2\sqrt{D_1/2}\right).
```

- **Lower estimate.** Independent histories give the square of the retained overlap as a lower bound on the mean product at one site. A second application of convexity gives the fourth power for pairs. [Pool.lean](../UniversalClique/Pool.lean) bounds the two losses from the diagonal and the shared edge. The key fact is that the squared norms of all the centered one-arm projections at a site sum to at most $K^4$.
- **Upper estimate.** Every binary output fails on one of the two branches. Bound the other branch's two weights by $K^2$. Replacing the discarded columns by their product law costs at most the indicated Pinsker term. [Columns.undo](../UniversalClique/MergeUpper.lean) checks that averaging their updates then restores the original arms exactly.

For $n\ge128K^4$, [finite_obstruction](../UniversalClique/MergeObstruction.lean) rules out having both $K^2 e_s\le1/128$ and $K^8D_s\le2/128^2$ for each branch. The [parameter proof](../UniversalClique/Parameters.lean) chooses $K$ and $\varepsilon$ first, then $R_0$, then a single $M$ working for all cutoffs in the finite interval. The cutoff itself can therefore depend on the law.

## Which estimates are available before the merge?

[HistoryChain.Records.bounds](../UniversalClique/HistoryRecords.lean) derives all three bounds of (3) from two finite branch laws, a reference law and record maps. The reference assumptions are in `Records.Reference`. In particular, the histories must encode exactly the data gained by adding a site or pair. Given a history under the reference law, the outside arms must be independent conditional on their vertex, and the two increments must have separate fillings. These requirements do not restrict the dependence of the arms under the secret branches.

The argument uses the [conditional KL chain rule](../UniversalClique/HistoryChain.lean), [arm budget](../UniversalClique/ArmBudget.lean) and [common history cutoff](../UniversalClique/HistoryChoice.lean). For the sum of the two branches' expected divergence increments, it gives $8C$ in place of the manuscript's $12C$ at the cutoff. The half-open interval $R_0\le R<2R_0$ contains $R_0$ candidate increments whose sum is at most $8CR_0$.

[LabelProjection](../UniversalClique/LabelProjection.lean) and [MeanTest](../UniversalClique/MeanTest.lean) derive the weighted error estimate $e$ above under explicit sampling and conditional law hypotheses. The event that the decoder fails can depend on a pair-only label. The condition `Screens` includes this event. It says that the conditional mean of an opposite-site test multiplied by the failure indicator, given the full local increment, depends only on the local site observation. This is what permits forgetting the labels to the history.

## Where the application still needs work

1. **Instantiate the record hypotheses.** Derive `Records.Reference` for the intended kernels. [BlockLocality](../UniversalClique/BlockLocality.lean), [ReadTwo](../UniversalClique/ReadTwo.lean) and [KLPacking](../UniversalClique/KLPacking.lean) provide the product and information estimates for this step. Verify `Screens` on the decoder event and identify the conditional costs under the sampling law used by the projected test.
2. **Construct the merged experiment.** Prove its marginals and conditional filling identities from the kernels after the two disjoint updates. [PairBridge](../UniversalClique/PairBridge.lean) derives the pair coupling from independent vertices, separate fillings and no-signalling. Prove the comparison projections for both branches, including the sampling identities that transport the single-history and column bounds into that same experiment.
3. **Connect to the rest of the proof.** Justify approximation on general observation spaces and construct the limiting array of Section 2 from the setup. [ProjectedEdge](../UniversalClique/ProjectedEdge.lean) proves the two Cauchy–Schwarz steps and resulting zero correlation in (11) under explicit copy, visibility and swap hypotheses. Those hypotheses still need to be verified for the array.

The predicate `Merge.Feasible` includes the comparison budgets as hypotheses. A proof of its eventual exclusion alone does not prove Lemma 1, Proposition 2 or the superlinear lower bound.
