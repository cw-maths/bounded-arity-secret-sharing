# From projected predictions to exact no-signalling arrays

[Finite factorization](FINITE_FACTORIZATION.md) · [Finite array obstruction](FINITE_ARRAY.md) · [Transfer](FINITE_TRANSFER.md)

**Verified scope.** Lean constructs a family of exact [array kernels](../UniversalClique/ArrayLaw.lean) and bounds its joint total variation error using local prediction errors. The main result here is [ArmRepair.repair_array](../UniversalClique/PublicRepair.lean). The outstanding application is to bound those errors for the same records extracted from a physical setup.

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

Start with the native law before adjoining decoder data. Encode rounded native marks on one randomly sampled set of roles. Fix the vertex feature toward the first prefix. Place all targets and the extra outside roles for [joint_window](../UniversalClique/GridWindow.lean) so that for **each** target pair the same outside data and all other edges can be read from its two full records. Prove the relabeling and `Reads` statements for the full, positive and mixed endpoint statuses. In particular the predictor for a mixed status must be available from one full vertex, the opposite public projection and the common outside information. Check that the two projections of the same pair reveal the same public mark.

Then use the disclosure bounds and `repair_array` to estimate the distance in [PublicTable.Fits](../UniversalClique/PublicTable.lean). This still requires the native observations to agree with the channel on the split reference. The two-stage decoder bound uses a product replica law. Its change of measure with the outside likelihoods, and the realization of the decoder kernels by private randomness with the required privacy and error, remain separate steps. [ChannelExtraction](../UniversalClique/ChannelExtraction.lean) is open.
