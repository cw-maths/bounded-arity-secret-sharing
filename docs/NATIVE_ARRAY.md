# From projected predictions to exact no-signalling arrays

[Finite factorization](FINITE_FACTORIZATION.md) · [Finite array obstruction](FINITE_ARRAY.md) · [Transfer](FINITE_TRANSFER.md)

**Verified scope.** [Native.split_array](../UniversalClique/NativeSplit.lean) proves the finite native comparison for the actual keys, on the same [channel](../UniversalClique/NativeChannel.lean) used for both secret branches and the split reference. The error can be made arbitrarily small for a fixed finite set of likelihood observations. The comparison concerns the **native marginal**. The outstanding step is to incorporate the decoder observations into this comparison.

## What the sampled experiment proves

Fix the number of targets, a minimum initial prefix length, a finite set of synthetic roles, a number of positive copies, a finite rounding alphabet and a TV tolerance. Lean chooses a reservoir threshold **before** the setup, the key alphabet, the key law and the rounding map. For reservoir size $R$ at least this threshold, take at least $2(R+1)$ ordinary positions and enough keys for all ordinary and synthetic positions. The two uniform injections select physical keys and grid positions. One placement and two prefix lengths work simultaneously for every target pair and both secret values.

- [probed and keyTable](../UniversalClique/NativeKeyTable.lean) draw the actual joint keys and independent probes given the original public value. A table entry records rounded likelihoods on any subset of the synthetic roles and at most two ordinary positions. At each endpoint a flag allows or excludes the real key. [design_for_key_tables](../UniversalClique/NativeKeyDesign.lean) shows that a likelihood predictor for a prescribed set size factors through the marks, including when using chosen copies. Its mean absolute error is measured under the product reference.
- [vertices and history](../UniversalClique/NativeVertices.lean) retain the whole first prefix as background. A target vertex includes its own marks and its marks toward this prefix. A second sample discloses the features of additional rows. Edges between these additional rows are omitted. The public announcement adds the projected vertices and the positive-positive marks on target pairs.
- [four_predictions](../UniversalClique/NativePrediction.lean) predicts a full pair, its two arms and its public mark before this announcement. The competing test keeps the outside history, all vertices and every other edge. [projected_view](../UniversalClique/NativeView.lean) verifies that the predictor sees only the specified endpoint projections. [retained_eq](../UniversalClique/NativeRetained.lean) and [retained_edges](../UniversalClique/NativeEdges.lean) justify the competing test after moving any pair into the two distinguished slots.
- [disclose_array](../UniversalClique/NativeDisclosureArray.lean) combines these predictions with the vertex estimate. For $n$ targets, initial vertex error $\eta$ and each prediction error at most $\varepsilon$, the total error is at most $2\eta+12n^2\varepsilon$. [sampled_array](../UniversalClique/NativeArray.lean) chooses both tolerances and obtains a family of exact no-signalling kernels keeping the true public marginal.

## What is preserved when the message is drawn?

The [outside set](../UniversalClique/NativeOutside.lean) contains the initial prefix and the extra past rows. The [extension](../UniversalClique/NativeExtension.lean) keeps the message and resamples missing keys and probes conditional on the target keys, public value and outside keys. [extend_project](../UniversalClique/NativeProbeLaw.lean) recovers the original triple with the probe law given the public value. After averaging over assignments, [channel_ref and channel_actual](../UniversalClique/NativeChannel.lean) identify the native marginal exactly in all three laws.

[channel_private](../UniversalClique/NativeExtendedPrivacy.lean) gives identical branch laws for the joint view containing both assignments, the setup public value, probes, message, one target key, the native announcement and that site's whole native record. [channel_decodes](../UniversalClique/NativeDecoder.lean) retains a common raw test for each pair with error at most twice the finite compression error in each branch. These statements use the same channel as the native estimate. Its total divergence bound follows from [OutsideChannel.cost](../UniversalClique/OutsideChannel.lean).

The distinction between these views matters. The projections used for privacy include extra coordinates that can be read when forming decoder bits. Conditioning the array model on all those coordinates could destroy its independence properties. The raw pair test still uses two original keys and the message.

## How to read the estimate

For an output $X$, retained data $H$ and a candidate conditional distribution $K$, write

$$
E(X,H,K)=\operatorname{TV}(P_{X,H},P_H K).
$$

[err_average](../UniversalClique/RevealMark.lean) proves this is exactly the mean conditional TV, with null values contributing zero. Use [charge](../UniversalClique/PublicRepair.lean) for the following three errors. For each pair $i<j$, retain the public data, **all** vertices and every other edge. [rest](../UniversalClique/ResampleEdges.lean) encodes the other edges as the function that inserts a replacement at the omitted entry.

- $e_{ij}$ predicts the entire edge from the public data and both endpoint vertices.
- $a_{ij}$ and $a_{ji}$ predict its two arms. Each predictor sees the public data and only its own vertex.
- Separately, $e_V$ compares the vertex tuple with a product given the public data.

The corrected law keeps the actual public distribution. With constant fillers and matching point masses on the unused square entries, its joint TV error is at most

$$
e_V + \sum_{i<j} (3e_{ij}+a_{ij}+a_{ji}).
$$

For nonconstant fillers the theorem also charges their full prediction errors. There is no factor for the alphabet sizes or the inverse probability of a public atom.

[repair_edge](../UniversalClique/ArmComplete.lean) trims the parts of the proposed edge law exceeding either desired arm marginal. It restores the missing mass by coupling the two deficits and the discarded label distribution. It keeps the proposed label marginal, and the TV cost is at most the sum of both marginal discrepancies. [repaired_error](../UniversalClique/EdgeError.lean) bounds each discrepancy in the retained joint law by the corresponding arm error plus $e_{ij}$. [resample_all](../UniversalClique/ResampleEdges.lean) then replaces one coordinate at a time in a bounded test. The replacement kernels satisfy both equalities even on vertex pairs absent from the observed law.

## Which estimates supply the inputs?

1. [Grid.vertex_factor](../UniversalClique/GridVertices.lean) freezes a finite feature at each live row. A suitable outside depth makes their joint law close to a product given the entire outside display. The feature can use fixed earlier data through the mark function. Its alphabet is fixed before the additional depth is chosen.
2. [Grid.full_span](../UniversalClique/GridFactor.lean) allows the number of extra roles in the full edge tests to grow as any prescribed function of the predictor depth. [Grid.joint_window](../UniversalClique/GridWindow.lean) uses this freedom to reserve space for the vertex estimate at a depth-dependent feature alphabet. The two estimates use one random injection. After choosing the edge depth, any embedded second grid may use disjoint fixed positions as background. Its own depth is chosen after its marks and placement are specified.
3. [disclose_vertices](../UniversalClique/PublicVertices.lean) handles the public projections of vertices and edges. The vertex error after disclosure is at most twice the sum of the initial vertex error and all public edge prediction errors. The public edge predictors may use the outside and the projected vertices. The resulting product updates each vertex separately.
4. [Grid.Projected.after_reveal](../UniversalClique/GridReveal.lean) updates an edge or arm predictor upon learning a public function of its output. The cost is at most twice the original joint error. The updated kernel takes only the old local input and the revealed value. This statement applies to any retained data that the full records determine and from which the local input can be read.

## Exact resumption point

Start at [split_array](../UniversalClique/NativeSplit.lean) and [rawTest](../UniversalClique/NativeDecoder.lean). Use the same pair decoders for the positive-positive tests, the one-zero tests and the final two-zero tests. The first two lists are functions of the private views already covered by `channel_private`. The next estimate needed is the analogue of (7) **under the split reference**, with the public decoder probes adjoined. Under this comparison the site kernels must read only the public announcement, public decoder probes and their own site. The pair kernels can additionally use both sites, their outputs and the pair label.

[product_decoder](../UniversalClique/DecoderFactor.lean) is under the product replica law. The original physical keys can be correlated. In particular, a small unweighted error under the replica law does not give the required estimate after weighting by outside likelihoods. Track the sample sizes carefully. The native reservoir threshold depends on the finite mark alphabet. Choosing this alphabet later to predict a likelihood on the entire selected outside set would require a separate argument. Also verify that any extra outside marks needed for the change of law can be discarded without giving them to the local kernels.

After this comparison, one still needs a common channel that realizes the local kernels using vertex and pair randomness, with both branch errors and privacy controlled as in [PublicTable.Fits](../UniversalClique/PublicTable.lean). [ChannelExtraction](../UniversalClique/ChannelExtraction.lean) remains unproved.
