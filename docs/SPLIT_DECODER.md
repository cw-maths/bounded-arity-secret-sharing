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

## Exact resumption point

The next problem is the dependence on $t$ when combining this result with [Native.split_array](../UniversalClique/NativeSplit.lean). That theorem chooses its outside depths **after** fixing the native mark alphabet. The split decoder theorem chooses the alphabet and its probe budget **after** fixing the outside count. Neither theorem currently supplies a simultaneous choice. There is also a display difference. The array theorem uses a single synthetic row and retains selected outside records. The present split theorem allows multiple synthetic copies and a more detailed native panel. Conditioning the array model on this whole panel would require proof.

Some parts of the comparison are already available.

- [channel_ref_replica](../UniversalClique/NativeDecoderProbesReplica.lean) writes the joint native and decoder observations of the array channel exactly as an average over its assignments of the corresponding replica experiments. [The bit identities](../UniversalClique/NativeDecoderProbesTarget.lean) identify the public, site and pair bits after permuting rows. These identities do not identify the two native panels.
- [channel_probed_public and channel_probed_site](../UniversalClique/NativeDecoderProbes.lean) give the common public law and exact singleton privacy on this channel. [channel_pair_bits](../UniversalClique/NativeDecoderProbesBits.lean) gives simultaneous error at most $2\delta$ for the whole table in each branch.
- [posterior_depth](../UniversalClique/PosteriorCoarseDepth.lean) allows the split reference to change with the outside set. It requires a fixed public probe alphabet and equality of successive public marginals on their overlap. [Models.with_probes](../UniversalClique/PosteriorCoarseArray.lean) then pays the public conditional dependence error once when adding $G$ to an array model.

**Next proof to try.** Carry the actual product predictors explicitly through [window_of_energy](../UniversalClique/TargetLayers.lean), [sequential_tilt](../UniversalClique/SequentialTilt.lean) and the recoding to local inputs. The existential sequential law alone does not identify its kernels as versions of the predictors used for the flags. Keep the longer mixed-bit histories in the fine model, then use the prefix projection in [Selective.repair](../UniversalClique/SelectiveDecoder.lean). Identify the fine predictors with versions on the same product experiment as [Native.channel_decoder_window](../UniversalClique/NativeDecoderWindow.lean). For the actual branches apply the two family bounds and [repair_keeps](../UniversalClique/SelectiveDecoder.lean) on their joint good event. For the split reference integrate [repair_tv](../UniversalClique/SelectiveDecoder.lean) over the fine base. This still requires fitting the fine observations between the two endpoints of the chosen windows, with the coarse views readable from the array and the site inputs readable from singleton-private observations. None of the estimates proves this simultaneous choice.

Finally the kernels must be implemented by one channel with private site and pair randomness. [ChannelExtraction](../UniversalClique/ChannelExtraction.lean), [MaximumGoal and AverageGoal](../UniversalClique/Consequences.lean) remain open in this development.
