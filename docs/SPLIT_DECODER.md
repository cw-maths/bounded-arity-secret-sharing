# The split decoder estimate in (7)

[Physical goals](UNIVERSAL_CLIQUE.md) · [Native array estimate](NATIVE_ARRAY.md) · [Transfer](FINITE_TRANSFER.md)

**Proved for a fixed number of outsiders.** [physical_split_decoder](../UniversalClique/SplitPhysicalTests.lean) gives both finite comparisons on one split reference, averaged over the random assignment. The estimate uses the same decoding functions for the public probes, one-site observations and final pair answers. The remaining transfer needs these estimates and the native array model on compatible observations and at compatible sample sizes.

## What to check

Fix $m$ targets, $t-m$ outside keys, price $C$ and positive tolerance $\varepsilon$, with $2\le m\le t$ and $3\le t$. Lean chooses the number of synthetic roles, finite score alphabet, rounding rule and a bound on the number of probe rows. All choices precede the key alphabet, setup, law and decoder. The setup must have enough keys to assign distinct physical indices to the roles. The theorem uses the same price tests as [Within](../UniversalClique/Setup.lean).

For a finite setup satisfying [Accurate](../UniversalClique/FiniteSetup.lean), a single table of tests works for all pair requests on its common good event. The [more general estimate](../UniversalClique/SplitDecoder.lean) works for **any** family of pair tests depending on the assignment, setup public value, message and the two selected values. It does not require accuracy. The chosen depths may depend on this family.

In [mixSplit](../UniversalClique/SplitMixture.lean), draw a uniform injection of roles into physical indices. Given this assignment, draw the target keys, outside keys, public value and message from [comparison](../UniversalClique/OutsideKeys.lean). This law draws the message and target tuple independently conditional on the public value and the outside keys. Positive copies are independent with each key's own marginal given the setup public value. Unused zero copies, including synthetic ones, are also independent draws given this value. [repSplit_joint](../UniversalClique/SplitReplicaTilt.lean) and [mixSplit_test](../UniversalClique/SplitMixture.lean) verify the projection and averaging identities. The fixed injection $b$ in the Lean statement only names the replica coordinates. The sampled injection varies inside the law.

A [native mark](../UniversalClique/SplitPredictor.lean) records a rounded likelihood on a visible support, using any subset of the synthetic roles and at most two of the $t$ ordinary roles. Other supports produce a missing symbol. [mixMark](../UniversalClique/SplitMixturePredictor.lean) aligns these observations across assignments. The display does not announce the sampled injection, message or raw keys.

The three selected depths satisfy $1\le u\le g\le l<N$. At each role, copy zero is distinguished. Positive copies are numbered from one in this description. The indices of [TargetBits](../UniversalClique/TargetBits.lean) run from zero in Lean.

| Symbol | Observation |
| --- | --- |
| $X$ | All native marks through row $l$, including marks with zero copies |
| $H$ | The part of $X$ with zero copies confined to the outside set |
| $G$ | Decoder bits with both copies positive through row $g$ |
| $U_i$ | Both orders of the decoder with zero at $i$ and a positive copy at another target through row $u$ |
| $D_{ij}$ | The decoder on the two zero copies, for every $i<j$ |

In [JointOn](../UniversalClique/JointDecoder.lean), the first error is the joint TV distance between the observed $(G,X,H)$ and the law obtained by keeping $(X,H)$ and resampling $G$ from its conditional law given $H$. Equivalently, one can keep $(G,H)$ and resample $X$ given $H$ by [posteriorGap_split](../UniversalClique/PosteriorCoarse.lean).

The second error is [LocalLaw](../UniversalClique/TargetBitsLocal.lean). Keep the actual joint law of $(G,X)$ and perform two draws.

1. Draw the $U_i$ independently. Site $i$ sees $G$ and native marks through $g$ with zero copies confined to $i$.
2. Given these draws, generate the $D_{ij}$ independently. A pair sees the public probes through $u$, native marks through $u$ with zero copies confined to the two endpoints, and its two generated site outputs.

Both errors are at most $\varepsilon$. [JointOn.combined](../UniversalClique/JointDecoderBound.lean) proves a single bound of $2\varepsilon$ for the **entire** observed tuple when performing both replacements. The kernels are normalized on every input, including inputs absent in the original law. They have no direct access to outside zero keys.

## Why the change of measure works

Start with the public value and message drawn jointly and the zero keys drawn independently from their conditional marginals given the public value. Write $P$ for this product experiment and $F=T\cup B$ for the targets and outside positions. The [density calculation](../UniversalClique/SplitProduct.lean) gives

$$
P_1=P\ell_F,\qquad P_{\rm split}=P_1 R_B,
\qquad R_B=\frac{P_{\rm orig}(M\mid Z,Y_B)}{P_{\rm orig}(M\mid Z)}.
$$

The ratio formula is understood on positive fibres. Lean uses a ratio of joint masses with zero on null denominators. The first factor restores the native joint key law. The second restores the dependence of the message on the outside keys. [SplitMixtureCost](../UniversalClique/SplitMixtureCost.lean) proves

$$
D(P_1\Vert P)\le Ct^2,\qquad
D(P_{\rm split}\Vert P_1)\le (\ln 2)C|B|.
$$

In particular, the second cost is measured against the law **after** the first tilt. [double_clip](../UniversalClique/DoubleClip.lean) first bounds the loss from the message tail, then chooses the native cutoff with this loss in mind. [split_truncation](../UniversalClique/SplitTruncate.lean) combines this with the actual [likelihood predictor](../UniversalClique/SplitMixturePredictor.lean). It gives a uniformly bounded native multiplier read from the native marks through one positive row, times a bounded factor depending on the hidden latent value and outside keys.

[hidden_tilt](../UniversalClique/HiddenTilt.lean) exchanges the other zero copies with fresh positive copies. A bounded test of the whole retained record then becomes readable from a finer outside observation. The change in squared prediction norm of the hidden factor bounds the error. This argument only approximates the projected law. It does not require the hidden ratio itself to be determined by the displayed marks.

[hidden_decoder](../UniversalClique/HiddenDecoder.lean) stabilizes that factor while finding the two local kernels. [target_window](../UniversalClique/TargetWindow.lean) reserves an arbitrarily prescribed further search interval after $g$ has been chosen. [hidden_posterior](../UniversalClique/HiddenPosterior.lean) uses it to fix $l$, testing the hidden factor times each atom of the now fixed $G$. [local_of_window](../UniversalClique/TargetBitsLocal.lean) removes the decoder probes beyond $g$ while keeping the native data through $l$. This order prevents the alphabet of $G$ from growing during the last search.

## Stability in the actual secret branches

[Native.physical_decoder_window](../UniversalClique/NativeStableDecoding.lean) controls the decoding loss from selective replacement. Fix $n\ge 2$ targets, a price $C$, a TV threshold $\tau>0$, an error budget $\varepsilon>0$ and any function $q$ with $q(j)>j$. Lean bounds the search depth by $N$ **before** choosing the setup, reservoir, probe count, outside count and observation alphabets. Supply at least $N$ ordinary probe rows. The theorem chooses one physical decoder table per accurate setup, valid for all the samplings.

For each pair and site, supply an increasing sequence of observations of [TargetData](../UniversalClique/NativeTargetCost.lean). This data contains both assignments, the public value, message, every positive probe and all target zero keys. It omits every other zero key. It describes what can be tested in the estimate. A site in the eventual construction must only receive its own permitted projection.

There are depths $d\le j$ with $q(j)\le N$. Predict each pair answer at depth $d$ and each site's mixed bits through row $d$ at depth $j$. In both cases use the conditional distribution under the product experiment. Now refine each input as far as its observation at $q(j)$. The intermediate input can be any function between these endpoints in the information order. [Version](../UniversalClique/DecoderDrift.lean) allows any normalized completion on null fibres. Flag an index when the TV distance between its two predictions exceeds $\tau$. Each individual flag is determined by its own refined input.

- In each actual branch, [channel_decoder_window](../UniversalClique/NativeDecoderWindow.lean) bounds the probability of any pair flag by $\varepsilon$ and of any site flag by $\varepsilon$. These bounds hold for each choice of refinements, without taking a union over possible choices.
- [replacePairs](../UniversalClique/NativeStableDecoding.lean) allows an arbitrary replacement answer if the pair or either endpoint is flagged. For a setup accurate to $\delta$, the probability of any incorrect answer after this change is at most $2\delta+2\varepsilon$ in each branch. This covers the whole table even if every replacement is wrong.

The key estimate is [channel_target_cost](../UniversalClique/NativeTargetCost.lean). For any test $0\le F\le 1$ of the indicated data and $K>1$,

$$
\mathbb E_{\rm actual,s}F
\le 2\left(\frac{Cn^2+(\ln 2)Cn+1}{\ln K}+K\mathbb E_{\rm product}F\right).
$$

At a fixed assignment each branch is dominated by twice the unconditioned law. [actual_target_cost](../UniversalClique/ActualTargetCost.lean) uses an auxiliary split conditioned on the targets themselves. Its message and conditioning keys have exactly their original joint law. The union of the two key sets has size $n$, so the existing divergence estimate charges only $n$ keys. This auxiliary calculation uses no disjointness or singleton privacy. Independent probes and averaging over the same assignments preserve the estimate. [driftTest_mean](../UniversalClique/DecoderDrift.lean) bounds the product probability by the sum of the atom prediction changes divided by $\tau$. Nested energy stabilization makes that probability small enough for the displayed estimate.

## Discarding longer site histories

[Selective.repair_tv](../UniversalClique/SelectiveDecoder.lean) gives a second estimate at each fixed fine base observation. Write $p_i$ for a fine site law, $f_i$ for the projection to the desired short history, and $q_i$ for the coarse site law. Given all fine histories $x$, the fine model samples pair answers independently with laws $P_e(x)$. The target coarse model uses $Q_e(y)$ given the short histories $y$.

1. At site $i$, keep $f_i(x_i)$ unless the projected law of $p_i$ differs from $q_i$ by more than $\tau$ in TV. In that case draw from $q_i$. These decisions use no other site's history. [Version.map](../UniversalClique/SelectiveDecoder.lean) proves that projecting a fine predictor gives a version for the short output at the fine observation.
2. With both $x$ and $y$ still available, compare $P_e(x)$ with $Q_e(y)$. Keep the old answer unless the distance exceeds $\tau$, in which case draw from $Q_e(y)$. Finally forget $x$.

If the original joint law has TV error $\alpha$ from the fine two-stage model, the resulting error from the coarse model is at most $\alpha+(|I|+|J|)\tau$ for site and pair index sets $I,J$. There is no penalty for frequent redraws under the reference. The proof compares pair laws before discarding $x$, so each comparison uses genuine conditional products. The site marginal identity [repair_site_test](../UniversalClique/SelectiveDecoder.lean) applies to each fixed input, without assuming that the old histories were independent.

[repair_keeps](../UniversalClique/SelectiveDecoder.lean) shows that when neither family is flagged at the original input, every positive output keeps the answers and projects the histories. This statement uses no forced redraws. The TV estimate also permits forcing redraws at affected pairs as a function of the two histories. The actual error argument needs the rule to keep correct answers when no flag occurs.

## Common depths and the two repair bounds

[Native.stable_split](../UniversalClique/StableSplit.lean) chooses one physical decoder and common depths for the split estimate and both actual-branch stability estimates. Fix $m$ targets and $w-m$ outsiders. The role count, rounded marks and probe budget $N$ may depend on $w$. They are fixed before the physical setup. Given enough probes and any layout of the roles, the depths satisfy

$$
c\le j < u \le g \le l < h \le N .
$$

The key order of choices is in [split_decoder_intervals](../UniversalClique/SplitDecoder.lean). The truncation uses one positive row. Keeping the same marks, the split argument can begin at $j+1$ for any $j$, with an upper bound $h=q(j)$ independent of the setup. Use this very function as the jump in the actual-branch search. The search first produces $c,j$. Apply the split estimate in the reserved interval. The fine site input has depth $g$ and its coarse version has depth $j$. The fine pair input has depth $u$ and its coarse version has depth $c$.

The link between the two measures requires more than existence of normalized kernels.

- [JointVersionsOn](../UniversalClique/JointDecoder.lean) retains the product conditional probabilities through the change of measure. [site_fibres and pair_fibres](../UniversalClique/TargetVersions.lean) show that the explicit local inputs and the small displays define exactly the same fibres.
- [layout_exists](../UniversalClique/AssignmentRestriction.lean) puts the targets at the selected physical keys when there are enough roles in the reservoir. Restriction of the uniform physical injection remains uniform even when the layout depends on the grid assignment. [targetProduct_mixed_test](../UniversalClique/TargetProductBridge.lean) transfers any target-visible test, allowing a separate permutation of probe rows at every key. Completing an omitted zero copy is harmless only for tests with the stated visibility.
- [PhysicalPredictors](../UniversalClique/PhysicalPredictors.lean) identifies the versions for the actual pair output and projected site output on the product experiment used in the stability estimates. The common-depth proof keeps **both** orientations of mixed site bits through row $c$. The small pair display can contain either orientation. The separate ordered projection theorem does not imply that the ordered history recovers this display.

For kernels from [JointVersionsOn.repair_bound](../UniversalClique/JointDecoderRepair.lean), any normalized coarse kernels and any projection give split-reference TV error at most

$$
2\varepsilon + \left(m+\binom m2\right)\tau .
$$

The comparison keeps the native panel, draws the public decoder bits using its outside part, then uses the coarse laws. [repair_calibrated](../UniversalClique/DecoderTransport.lean) integrates over the base. The public error is paid once. This estimate alone imposes no locality requirement on the coarse laws.

[actual_repair_error](../UniversalClique/ActualRepair.lean) uses the two-way prefix projection, no forced redraws and coarse product versions on the displayed local inputs. Under target placement as in [layout_exists](../UniversalClique/AssignmentRestriction.lean), the stability and original error bounds supplied by [stable_split](../UniversalClique/StableSplit.lean) give error at most $2\delta+2\varepsilon$ for the entire repaired pair table in each branch. The proof checks the intermediate observation conditions and the fine predictor identities, including the effect of null fibres. Coarse versions exist by [version_exists](../UniversalClique/DecoderDrift.lean) and nonnegativity of the native target product. These estimates still have to be realized together with the array model.

## Retaining exactly the sampled outside keys

For the array with first prefix $s$ and second prefix $\ell$, [outsiders_card](../UniversalClique/OutsideLayout.lean) gives $2s+\ell m$ distinct outsiders. [outside_layout](../UniversalClique/OutsideLayout.lean) puts the targets and outsiders at exactly these physical keys and simultaneously puts every synthetic role at a prescribed distinct synthetic address. It requires space for the ordinary roles and the chosen injection of synthetic roles. The finite role counts must therefore be fixed before choosing the physical size threshold.

[Native.channel_ref_mixed](../UniversalClique/OutsideBridge.lean) transfers arbitrary tests using those zero copies and all positive probes. The channel resamples other keys and the unrestricted zero-copy laws need not match. [Native.channel_ref_decoder](../UniversalClique/OutsideDecoder.lean) proves the exact joint marginal identity for all pairs, both directions of every site history, the public decoder probes and the native block whose zero copies lie in the sampled ordinary set.

[JointVersionsOn.repair_restricted](../UniversalClique/JointDecoderRepair.lean) allows the full native block to be projected to this block at no extra TV cost. Its product versions still use the original local arguments. [retained_site and retained_pair](../UniversalClique/RetainedInputs.lean) identify the projected inputs at both fine and coarse depths with those on the target data, even when the generated site tuple never occurred in the original experiment. [channel_ref_repair](../UniversalClique/ChannelRepair.lean) applies the joint bound to the physical reference channel.

## Choosing observations before the later sample size

[FiniteScore.prediction_limit](../UniversalClique/PredictionLimit.lean) implements one order of limits in Section 2 using only bounded real scores. Use a common ultrafilter on a sequence of setups, for example a free ultrafilter containing all tails of a counterexample sequence. For each setup give a family of candidate displays with a size function and a uniformly bounded starting choice. The sizes should bound all parameters needed later, including the number of ordinary background roles, the rounding alphabet size and the number of probe rows.

Lean chooses one display per setup with a **uniform** finite size bound $N$. For each later fixed $L$, on a set in the ultrafilter, **every** candidate of size at most $L$ that increases all the energies changes each by at most $\eta^2$. Otherwise a violating candidate could be chosen at each step on a set in the ultrafilter. Iterating would increase the sum of a fixed finite list of bounded scores beyond its bound. Only a finite intersection of sets is needed for this contradiction. The good set may depend on $L$.

- [channel_prediction_limit](../UniversalClique/DecoderLimit.lean) uses the product energies and the target cost inequality to give the actual-branch drift bound, allowing different input types at the two endpoints. The target placement and output family must be fixed within a reservoir during the search. The bound covers both secrets, every legal outside depth and every intermediate refinement. [actual_repair_views](../UniversalClique/ActualRepair.lean) now permits distinct coarse site and pair displays with the required readouts. It still bounds the entire repaired table error by $2\delta+2\varepsilon$. The original same-display theorem follows from it.
- [channel_public_overlap](../UniversalClique/PublicOverlap.lean) evaluates any common public observation on the original setup. Two split channels with the same selected target set at each assignment agree on the observation even if the outside sets differ. [Disclosure.probes_overlap](../UniversalClique/PublicLimit.lean) applies this to the short display together with fixed positive-positive decoder probes whenever the later public display determines the short one.
- [public_prediction_limit](../UniversalClique/PublicLimit.lean) uses that identity to compare posterior errors at **any intermediate announcement** $K$ between the chosen short display and a later fine display $C$. On the later reference law, for every native output $X$, the gap given $K$ is at most the gap given $C$ plus $\varepsilon$. The bound does not by itself show that the latter gap is small.

## Multiple probes at each synthetic address

[multi_split_array](../UniversalClique/MultiProbe.lean) fixes the observed synthetic address type $B$, ordinary probe budget $u$, rounding alphabet and tolerance. The mark is the table of all old likelihood marks with one of $u+1$ rows selected independently at each synthetic address. The physical probe count $t\ge u$, larger synthetic reservoir $E$ and embedding of $B$ into $E$ can all be chosen **after** the array threshold $N$. The proof keeps the bound $s+(D+1)m\le N$ from the [array search](../UniversalClique/NativeArray.lean), even for a reservoir of size $R>N$. In particular the number of ordinary outsiders $2s+\ell m$ is at most $2N$.

- [multiTable_project](../UniversalClique/MultiProjection.lean) recovers the entire smaller mark by restricting the synthetic addresses, rows and rounding map. This is pointwise, without any support hypothesis. [multiTable_split](../UniversalClique/MultiProbe.lean) identifies an individual entry with the split mark for a visible support mapped to those columns.
- [multi_public](../UniversalClique/MultiPrivacy.lean) makes the announcement eligible for the public prediction search. [multi_private](../UniversalClique/MultiPrivacy.lean) proves exact equality between actual branches for the announcement together with a whole native site, both injections, the public value, all probes, the message and that site's real key. This does not allow simultaneous release of two sites.

## From the fine split display to the array

[Native.Table.fine_comparison](../UniversalClique/TableComparison.lean) proves the fine public estimate from the setup cost bound. Fix the number of targets $m$, total ordinary count $w$, array probe depth $u$, public decoder depth $c$, price and error $\varepsilon$. Lean chooses the role counts $n,d$, a finite rounding and a bound $N$ before the setup. For a placement with $w=m+2s+\ell m$, allow any array rounding and decoder, any injection of the observed synthetic addresses into the reservoir, and any $t\ge N$. The ordinary and synthetic reservoirs must accommodate $n$ and $dn$ positions respectively, with at most $dn$ observed synthetic addresses.

On the physical split reference let $G$ be the first $c$ rows of public decoder probes, $X$ the full native vertex and edge records, and $K$ the actual array announcement. Lean constructs a public display $H$ with

$$
H\text{ determines }K,\qquad
d_{\rm TV}(P_{G,X,H},P_H P_{G\mid H} P_{X\mid H})\le\varepsilon .
$$

The same choice retains the local part of (7) in the replica experiment. Its depths satisfy $\max(u,c)<j\le g\le L<N$. Here $H$ is a depth $L$ panel with both the truncation and array roundings. [panel_public](../UniversalClique/TableComparison.lean) proves that the only zero copies needed for $H$ belong to the outsiders. This permits the panel as a candidate in the public prediction search. The estimate does **not** replace conditioning on $H$ by conditioning on $K$.

- [positions_exist](../UniversalClique/TableLayout.lean) uses [ordered_outside_layout](../UniversalClique/OutsideLayout.lean) to keep each outsider at a fixed slot across assignments. The synthetic placement extends the already specified array injection.
- [TableAddress](../UniversalClique/TableAddress.lean) and [read_entry](../UniversalClique/TableRead.lean) identify a table entry at a fixed replica address. Each synthetic position may use a different positive row. Ordinary probe row $i+1$ becomes replica $i$. Synthetic rows keep their indices. On a diagonal query the second endpoint is omitted.
- [agree](../UniversalClique/TableBlock.lean) and [TableRecords](../UniversalClique/TableRecords.lean) give the pointwise projections. The announcement needs only outside zero copies. A single site including all its arms adds just that site's zero copy. All targets together suffice for the entire native record.
- [panel_gap and records_gap](../UniversalClique/TablePosterior.lean) discard unused zero keys before transporting the joint law to the channel. They then restrict the probes and read off the array records without increasing the error. This order matters because the channel resamples unused keys.

## Moving a short public panel into a later array

[Native.Table.transport_short](../UniversalClique/TableTransport.lean) proves the reverse public readout needed for the prediction search, including when the target slots move. Take an earlier public panel $H$ as in [fine_comparison](../UniversalClique/TableComparison.lean), with two rounding components. In the same physical reservoir and setup, take a later array with a possibly different placement and outside set. Its initial prefix must fit the earlier ordinary outsiders, its synthetic addresses must fit all $dn$ earlier synthetic positions, its probe budget must cover the earlier depth $L$, and its rounding must project to both earlier roundings. The later announcement $K'$ then determines a panel $H'$ such that

$$
\operatorname{Law}_{\rm old}(G,H)=\operatorname{Law}_{\rm new}(G',H').
$$

Here the two laws are the respective split references. The probes use the same physical decoder and depth at the two sets of target slots. No pointwise equality of the probes across placements is asserted.

- [missing and represent](../UniversalClique/TableInverse.lean) distinguish two cases by the support of the query in the fixed template. An invisible support always gives a missing mark. Otherwise pad the at most two ordinary positions to two distinct endpoints, omitting unused endpoints in the query. Select the required positive row at each synthetic position.
- [recover](../UniversalClique/TableRecover.lean) projects a larger mark to these queries. [prefix_reads](../UniversalClique/TablePrefix.lean) locates the required entries in the initial prefix, public vertices and upper triangle. [short_layout](../UniversalClique/TableShort.lean) fits any number of ordinary outsiders up to twice the prefix depth. It does not require any edges between later past rows.
- [public_pair_mass](../UniversalClique/TablePublicLaw.lean) evaluates the joint law on the original setup. Undoing the row permutations and averaging over the restricted injection removes dependence on both placements. This uses the fact that the panel is public for the corresponding split.

## Public decoder probes in the sampled model

[Native.Table.sampled_probes](../UniversalClique/TableModel.lean) combines the public part of (7) with the native array model. It applies along an ultrafilter of finite reservoirs whose slot, synthetic key and probe budgets grow, with the setup price uniformly bounded. Fix $m\ge2$, an error tolerance $\varepsilon>0$, a public decoder depth $c$, a physical test table per setup and an optional earlier rounding into a common finite alphabet. Each reservoir must admit at least $m$ slots of depth and $c$ probe rows.

Lean chooses uniform bounds $N,Q$ and roundings into $N+1$ symbols from which the earlier rounding can be recovered. Eventually, for **every** injection of $N+1$ synthetic positions, there is a placement with initial depth $s\ge N+1$ and $s+(D+1)m\le Q$. On its split reference the TV error in [ProbedModel](../UniversalClique/TableModel.lean) is at most $3\varepsilon$. The comparison retains the true joint law of the announcement and the first $c$ public decoder rows. Its vertex and edge kernels depend only on the announcement. They satisfy the exact arm marginal identities. The equality of the native marginal in each accurate branch is also retained. The model here still lacks the private decoder histories and pair answers.

1. [Candidate](../UniversalClique/TableChoice.lean) charges for the role counts, outside count, depth and product alphabet. Even the initial candidate exists uniformly. [public_search](../UniversalClique/TableSearch.lean) applies the energy search to these movable panels. At each probe atom the selected energy is no larger than the energy at the later announcement by the joint law identity in [transport_short](../UniversalClique/TableTransport.lean). This works across different placements.
2. [announcement_gap](../UniversalClique/TableGap.lean) applies the fine comparison for each later ordinary count $w$. Coarsening from its fine panel to the actual announcement costs at most another $\varepsilon$, giving posterior gap at most $2\varepsilon$. The later bound on $w$ need not be known during the search. A finite intersection handles every $w$ in that range.
3. [multi_split_array](../UniversalClique/MultiProbe.lean) now fixes $Q$ from the chosen alphabet, probe depth and address count. Use $w\le m+2Q$ in the preceding step. [Models.with_probes](../UniversalClique/PosteriorCoarseArray.lean) adds the native error $\varepsilon$.

## Exact resumption point

The following facts are also available for assembling the two comparisons.

- [channel_ref_replica](../UniversalClique/NativeDecoderProbesReplica.lean) handles the assignment average. [The bit identities](../UniversalClique/NativeDecoderProbesTarget.lean) and the [retained channel comparison](../UniversalClique/ChannelRepair.lean) handle the decoder and its repair.
- [channel_probed_public and channel_probed_site](../UniversalClique/NativeDecoderProbes.lean) give the common public law and exact singleton privacy on this channel. [channel_pair_bits](../UniversalClique/NativeDecoderProbesBits.lean) gives simultaneous error at most $2\delta$ for the whole table in each branch.
- [posterior_depth](../UniversalClique/PosteriorCoarseDepth.lean) allows the split reference to change with the outside set. The public marginal identity above discharges its overlap requirement for nested public observations at the same targets. [Models.with_probes](../UniversalClique/PosteriorCoarseArray.lean) then pays the public conditional dependence error once when adding $G$ to an array model.

### Moving local predictors before the public search

- [symmetric_channel_pair_bits](../UniversalClique/NativeDecoderProbesBits.lean) orders the keys by physical index. This gives symmetry for arbitrary inputs and preserves the whole-table error bound on each branch. [stable_split](../UniversalClique/StableSplit.lean) now returns that property as well.
- [ordered_public and twoWay_eq](../UniversalClique/TableOrient.lean) recover both orders from the upper triangle and one mixed list per site. In particular `bothBits` is a fixed prediction target on all target data, independent of the candidate.
- [private_panel](../UniversalClique/TablePrivate.lean) recovers the native marks. [short_private](../UniversalClique/TableLocal.lean) produces a common placement for all site and pair readouts. A site needs the announcement, public probes and its own record. A pair needs both endpoint records, their upper label and the endpoint mixed histories in addition to the public data. This equality test concerns actual histories. The extension to arbitrary replacement histories is given below by `Candidate.implement`.
- [pair_energy and site_energy](../UniversalClique/TableEnergy.lean) identify each prediction score with an expression on the assignment mixture independent of the slots. [pair_search and site_search](../UniversalClique/TableDrift.lean) use these identities to select bounded candidates before the slots are chosen. Each estimate applies to every later bounded candidate at any common target placement. The `DriftBound` conclusions still require the readouts and versions in their definition.

### Fine and coarse inputs on the same target data

[short_private](../UniversalClique/TableLocal.lean) and [fine_comparison](../UniversalClique/TableComparison.lean) now retain the positions and address maps needed by both sides of the comparison. [repair_reads](../UniversalClique/TableRefinement.lean) proves that the fine site and pair inputs determine the short panels on all target data. The proof disables the zero copy at every prior slot. It only enables zero copies of targets in the specified singleton or pair. [fine_input](../UniversalClique/TableFineInput.lean) supplies a bounded candidate whose panels determine those fine inputs. It uses the product of the two roundings in the first component of the candidate, with a trivial second component.

### Common finite experiment and replacement histories

[finite_common](../UniversalClique/TableThreshold.lean) gives a single $n$ for fixed $m\ge 2$, cost cap $C\ge 0$ and positive tolerances $\tau,\varepsilon$. At every $k\ge 2(n+1)+n$ it works for every finite nonempty alphabet, setup within the cap and accuracy parameter $\delta$ for which the setup is accurate. It returns the marginals, symmetric tests with simultaneous error at most $2\delta$, and [Common](../UniversalClique/TableCommon.lean). The threshold is existential.

- The pair size bound $c$ fixes the mixed history alphabet before the site search. The public probe depth $d$ dominates both short depths. Reindexing outside an ultrafilter-large set twice supplies pointwise resource bounds without losing either search. The array rounding recovers both candidates' first roundings. The sampled array has error at most $3\varepsilon$ with its public probes.
- [Matched](../UniversalClique/TableMatch.lean) supplies one fine placement with the outside equality, the address injection, joint split estimate and both drift bounds. For every possible outside count in the bounded sample, [fine_input](../UniversalClique/TableFineInput.lean) puts the two fine observations below a single bounded competitor. The coarse placements are still free. The proof of [uniform_common](../UniversalClique/TableThreshold.lean) removes the ultrafilter by contradiction.
- Use [Candidate.implement](../UniversalClique/TableImplement.lean) with the pair candidate $A$ at $c$ and the site candidate $B$ at $d$. Apply the pair readout from $A$ and the singleton readout from $B$. Both may use the same model from `ProbedModel`. [replacement_actual](../UniversalClique/TableReplace.lean) proves agreement at actual histories. The total extension uses an empty display when no target datum realizes the supplied observation.
- [actual_error](../UniversalClique/TableActual.lean) produces total coarse versions $W,Q$ for these placements. For every compatible choice of fine versions $F,G$, the repaired table fails with probability at most $2\delta+2\varepsilon$ in each actual branch. Apply this with the positions and drift bounds of `Matched` and take the second projection for its mark implication. [site_privacy](../UniversalClique/TableSitePrivacy.lean) proves equality of the two actual laws on the public observation, native site, fine site input and unprojected history jointly. This includes the information used for the site flag.

### Private tables and the common channel

[LocalDraw](../UniversalClique/LocalDraw.lean) takes two local address functions and two families of probability laws. Fix the public observation. A site can use its vertex and **all** its arms to choose an address. Each pair can use its two records, label and repaired endpoint histories. The two answers must be available to a deterministic decoder even on events of zero probability in the coarse model.

- [PrivateTable.encode_reference](../UniversalClique/PrivateTable.lean) draws an independent table of answers for every site and every upper label. Overwrite the addressed entry with the supplied answer. Reading it back always succeeds on the support of the encoding kernel. Under the specified two-stage law, integrating out the pair answers first restores the entire label table law for each history. Integrating out histories restores the vertex table law. No conditioning on the probability of an answer is necessary.
- [Kernels.seeded](../UniversalClique/PrivateArray.lean) puts the site tables in the vertices before sampling arms. It preserves both arm marginals for all vertex values. [LocalDraw.reference](../UniversalClique/LocalDraw.lean) identifies the full law under ideal two-stage answers. The actual branch uses the same encoding rule. [LocalDraw.privacy and error](../UniversalClique/LocalPrivacy.lean) preserve exact singleton privacy of the record together with its repaired site history and bound the ordered-pair error by the probability of any incorrect repaired answer, respectively.
- [repair_private](../UniversalClique/RepairSingleton.lean) proves the required singleton equality after repair from equality of the public value, native site, fine predictor input and original history. The second stage integrates out, even for forced redraws.
- [project_repair](../UniversalClique/RepairProjection.lean) allows the comparison base weight to differ from the true one. If the repair TV error is $α$, projecting away all answers bounds the base discrepancy by $α$. Restoring the true base with the same coarse kernels costs at most another $α$. [public_reference](../UniversalClique/LocalReference.lean) and [channel_distance](../UniversalClique/LocalChannel.lean) give a bound $2α+β$ on the final joint law including its public value, where $β$ is the array model error. The channel uses the original selection, targets and outsiders. Its output rule is shared by the reference and both branches.

### Next proof to try

1. Instantiate `LocalDraw.channel_distance` for the witnesses in `finite_common`. Set the public type to **(public probes, announcement)** in the order used by [ProbedModel](../UniversalClique/TableModel.lean). Swap inputs when applying `Candidate.implement`. For each public value take the site address from candidate $B$, the edge address from $A$, and the laws $W,Q$ from `actual_error`. The two readout lemmas must apply to the same sampled model. Take $o$ to be `channelObservations`. Factor the projection $g$ from its retained base to (array, public value) using [probe_reads](../UniversalClique/TablePosterior.lean), [records_reads](../UniversalClique/TableRecords.lean) and `factor_readout`. Use the dummy arm supplied by the sampled model.
2. Apply [channel_ref_repair](../UniversalClique/ChannelRepair.lean) with coarse inputs defined by these projections on **every** retained base, and its fine versions $F,G$ in `actual_error`. The expected bound is $α=2ε+(m+\binom m2)τ$, $β=3ε$, hence $7ε+2(m+\binom m2)τ$ overall. Use [retained_site and retained_pair](../UniversalClique/RetainedInputs.lean) to rewrite the channel on actual draws.
3. For each branch rewrite with `OutsideChannel.post_law` and `LocalDraw.release_actual`. Apply `repair_private` to [site_privacy](../UniversalClique/TableSitePrivacy.lean) after matching the public tuple order. For each public value of positive weight, [public_slice](../UniversalClique/LocalReference.lean) reduces the array law to `push (d w).emit` of a slice. Normalize that slice and use `LocalDraw.privacy` and `LocalDraw.error`. Establish the common public law via [channel_public](../UniversalClique/NativeDecoderProbesLaw.lean) and [multi_public](../UniversalClique/MultiPrivacy.lean). Restrict the output to the positive support, with a default supported value on null inputs, and check the three bounds in [PublicTable.Fits](../UniversalClique/PublicTable.lean).

The application to the sampled witnesses, normalization and final parameter choices still need proofs. [ChannelExtraction](../UniversalClique/ChannelExtraction.lean), the transfer and [both physical goals](../UniversalClique/Consequences.lean) remain open.
