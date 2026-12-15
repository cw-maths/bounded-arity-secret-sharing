# A finite obstruction for two histories

[Back to the one-bit review guide](UNIVERSAL_CLIQUE.md)

**Proved in Lean.** For fixed information budget, two separate histories satisfying the local conditions below cannot both give small decoder error on a sufficiently large tested pool. The proof builds the merged experiment. The main open step within finite Lemma 1 is to obtain these local inputs together from the original global laws. The superlinear lower bound for secret sharing remains conditional on `CliqueObstruction`.

## What the new theorem assumes

Read [Disjoint.eventual_exclusion, Possible and Sources.Bounds](../UniversalClique/LocalExclusion.lean) together. For every $C\ge 0$ there are $\varepsilon>0$, $R_0>0$ and $M$ such that for **every** tested pool size $n\ge M$ and **every** $R_0\le R<2R_0$, the following finite data cannot exist. All logarithms in the information estimates are natural.

| Input | What to check |
| --- | --- |
| Common reference | A shared outer choice, independent vertex draws and local edge laws. The two arm marginals of an edge given both vertices depend only on their own vertices. The arms of a single site are drawn independently given its vertex. See [PoolKernels](../UniversalClique/PoolKernels.lean) and [External](../UniversalClique/External.lean). |
| Two histories | Each history has a summary and a column of observed arms for every tested site. Its law is dominated by a reference law with [conditionally independent columns](../UniversalClique/IndependentColumns.lean) given the summary. Each history has mean KL divergence at most $4CR$ from its reference. |
| Two branch laws | Given one history and a tested pair, the branch supplies a joint law dominated by the labelled reference. Its endpoint marginals agree with the one-site laws for every partner. The reference draws the extra labels to the history independently given the two observed sites, each using only its own site. See [LabelledTest](../UniversalClique/LabelledTest.lean). |
| Privacy | Average out each history under its own branch law. The mean total variation distance between the resulting singleton laws is at most $1/4$, averaged over the outer choice and the tested site. |
| Error and information | The same Boolean decoder has ordinary error at most $\varepsilon$ for each branch. It sees the tested pair record and outer choice, with no history values or private labels. In each branch the mean one-site KL is at most $4C$, the mean cost for each directed arm is at most $4C/(n-R)$, and the mean pair comparison KL is at most $8C/R+8C/(n-R)$. See [BranchTest.Budget](../UniversalClique/BranchBudget.lean). |

### How the proof constructs a single experiment

1. [Draw the shared edge](../UniversalClique/CorePair.lean) and the two sites' other internal arms. The sampling record includes unused draws for the overwritten arm coordinates. An application can ignore them. [Attach two groups of outside arms](../UniversalClique/DisjointBanks.lean), each updated from the history facing that group. Lean proves the one-site marginals and conditional filling identities of the resulting pair.
2. [Remove each site's private labels](../UniversalClique/ExtraLabels.lean) by conditional averaging. The failure event can still read the shared pair label. [BranchTest.Budget.error_le](../UniversalClique/BranchBudget.lean) proves the weighted error estimate from ordinary error and information costs. The same site weight works for every partner.
3. [Discard each history in turn](../UniversalClique/BankTrials.lean). Averaging the updates under the product reference restores the original arms. [Packing ordered pairs](../UniversalClique/OrderedPacking.lean) bounds the expected two-column divergence by $2D_{\mathrm{hist}}/(n-1)$, where $D_{\mathrm{hist}}$ is that history's mean divergence. This works for odd $n$ as well. Since $D_{\mathrm{hist}}\le 4CR$, the [column estimate](../UniversalClique/ColumnBudget.lean) is at most $8CR/(n-R)$.
4. [Sources.Bounds.feasible](../UniversalClique/LocalExclusion.lean) supplies every condition of the earlier merged-experiment theorem below. It sets the analytic size parameter $N=n$, the tested pool size. Compared with using all $m$ sites, this weakens the estimates with denominator $m-R$ to ones with denominator $n-R$. The latter still suffice as $n$ grows. The clipping level is chosen inside the proof.

## What the experiment tests

Each branch corresponds to one value of the secret. Choose a partition and a history length, then draw the two histories independently given those choices. A history records both the selected sites and their observations. The sites tested afterwards belong to a third pool. Nothing requires the two histories to be possible together under a single law.

At each tested site start from a common reference marginal. Each history changes the density on the arms facing that history. Multiply the two density changes to form the merged marginal. Each branch also supplies a weight in $[0,K]$ for the site. In the intended application the weight is the conditional mean of the clipped likelihood of a full increment, after forgetting the extra labels to the history.

Choose two distinct sites uniformly in order, and draw their joint record under the corresponding merged pair law. The statistic $T$ is the expected product of the four weights, one for each site and branch. Its two estimates must use **the same law of trials**. The pair law can depend on the chosen pair. The two weights at one site are fixed before the other site is chosen.

## The intermediate contradiction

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

[PartitionSampling](../UniversalClique/PartitionSampling.lean) checks a convenient alternative to splitting the sites into three equal pools. Reserve $R$ positions for each history and test the remaining $m-2R$ positions. Choose one uniform permutation and one uniform length $r<R$. Use the first $r$ positions in each reserved group. For either branch separately, Lean proves the correct averages for the history, singleton increment, tested pair and singleton privacy discrepancy. The two histories can therefore use the same permutation and length.

## Where the application still needs work

1. **Derive the record laws.** Prove `Records.Reference` for the original finite array. Verify that the conditional reference records, after reordering the arms, have the local kernel and label distributions above. This includes the conditional product of the columns. Null histories need normalized versions of the local laws.
2. **Identify the costs.** Show that one and the same choice of data realizes the global history, increment, arm and pair divergences and the decoder and privacy tests. The sampling identities and `Records.bounds` then provide the needed averages. This identification remains to be proved. It is the link between the two finite results.
3. **Connect to the rest of the proof.** Justify approximation on general observation spaces and construct the limiting array of Section 2 from a setup. [ProjectedEdge](../UniversalClique/ProjectedEdge.lean) proves the two Cauchy–Schwarz steps and resulting zero correlation in (11) under explicit copy, visibility and swap hypotheses. Those hypotheses still need to be verified for the array.
