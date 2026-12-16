# Finite factorization in (7) and (11)

[Physical goals](UNIVERSAL_CLIQUE.md) · [Finite transfer](FINITE_TRANSFER.md) · [Audit](../CliqueAudit.lean)

**Status.** This page explains the original two finite approximations in joint total variation (TV). See also the [split decoder estimate](SPLIT_DECODER.md) for the change of measure to correlated keys and the message. For any positive tolerance, the required sample sizes are bounded before the underlying law is given. The exact infinite statements and the transfer to the physical lower bound remain open in this formalization.

| Question for review | Statement | Definitions to check |
| --- | --- | --- |
| Can the decoder outputs be sampled in two local stages? | [Replica.product_decoder](../UniversalClique/DecoderFactor.lean) | [DecoderLaw](../UniversalClique/DecoderLayers.lean), [Sequential](../UniversalClique/LocalProducts.lean), [pairInput](../UniversalClique/ReplicaInputs.lean) |
| How can one keep a hidden variable out of the competing test? | [Replica.separate](../UniversalClique/ReplicaSeparate.lean) | `VisibleInput`, `Separated` in the same file |
| Can the full records be retained when predicting a projected edge? | [Grid.full_records and Grid.sampled_records](../UniversalClique/GridFactor.lean) | `Projected`, [view](../UniversalClique/GridView.lean), [records on a prefix](../UniversalClique/GridRecords.lean) |

Throughout, [Reads](../UniversalClique/FiniteScore.lean) means that equal values of the first observation force equal values of the second. [kernel](../UniversalClique/AtomKernel.lean) is the conditional probability of an output atom, evaluated at the observed input. A joint TV estimate retains the distribution of the conditioning variables. It allows larger conditional errors on rare observations.

## (7) Sample the sites, then the pairs

Fix finite sets of roles and distinct unordered target pairs, finite mark and pair-output alphabets, an initial depth $e$ and an error $\varepsilon>0$. Lean bounds the number of replicas before seeing the hidden alphabet, key alphabet, weights, observation functions or decoder. Given a latent value $W$, [the reference sampler](../UniversalClique/ReplicaProduct.lean) takes an independent zero copy and positive copies at every role. The key law may depend on $W$ and the role. The sampler models the product reference. The keys of the physical scheme can be correlated.

A mark reads at most one copy per role. Its first argument selects native data or decoder data. Unused marks may be constant. The final test on a pair can use any marks through depth $e$ with zero copies confined to that pair. In particular it can use the two-zero decoder bit at depth zero.

Lean finds $e\le d\le k$ with the following comparison. Let $H$ contain every native mark and every positive-only decoder mark through $k$. Let $U_i$ record the decoder marks through $d$ whose only zero copy is at $i$. Write $V_{ij}$ for the final pair tests. The law of $(V,U,H)$ is within $\varepsilon$ of the following experiment.

1. Draw $H$ from its actual marginal.
2. Independently draw the $U_i$. The input to the kernel for $i$ consists of the positive-only data and native marks with zero copies confined to $i$, through $k$.
3. Independently draw the $V_{ij}$ given these data. The input for $ij$ consists of $U_i,U_j$ and the part of $H$ through $d$ with zero copies confined to $i,j$.

Every individual kernel is nonnegative and sums to one on every input. This matters when independent site draws produce a tuple outside the original support. [LocalProducts](../UniversalClique/LocalProducts.lean) completes each kernel on its own inputs before composing. [KernelCompose](../UniversalClique/KernelCompose.lean) adds the two TV errors.

**Why two depths?** In a test for a pair, moving the other zero copies into fresh positive slots turns adjacent pairs into site observations. Those observations grow with the depth. [NestedAtoms](../UniversalClique/NestedAtoms.lean) first finds an interval on which all pair predictions change little in mean square. Its lower endpoint fixes the entire alphabet of the site outputs. The site predictions can then stabilize at a finer depth inside the interval. [ReplicaLayer](../UniversalClique/ReplicaLayer.lean) bounds each replacement by swapping at the finer depth. The test retains the whole competing display. The cost of [passing to a product](../UniversalClique/KernelProduct.lean) depends on the output alphabet.

**The hidden-variable step is separate.** [Replica.separate](../UniversalClique/ReplicaSeparate.lean) allows a fixed finite output read from $W$, retained zero copies and an initial segment of probes. Its joint law with the full display can be approximated by resampling from the smaller display that omits all other zero copies. For a native-only display the decoder marks can be constant. This gives a tool for steps 1 and 4 of (7). Its depth is selected separately. [hidden_decoder](../UniversalClique/HiddenDecoder.lean) and [hidden_posterior](../UniversalClique/HiddenPosterior.lean) now treat the hidden density directly in one search with three probe depths.

## (11) Keep both full endpoint records

Consider two disjoint lists of roles, one for each endpoint. Each has one distinguished role and $R$ reservoir roles. Marks are indexed by two finite sets of roles tagged with a status. The tag `false` denotes the selected projection and `true` denotes the full status. A mark may encode several observations. The application must use the corresponding status projections consistently.

[Grid.full_records](../UniversalClique/GridFactor.lean) assumes invariance under separate permutations of the two lists, realized by weight-preserving permutations of the sample space. [Grid.sampled_records](../UniversalClique/GridFactor.lean) derives this from a single uniformly random injection of both lists into the physical roles, independent of the background data. Marks can use the background and the tagged physical images of their supports.

Fix a finite family of tests, finite mark and output alphabets, an initial depth $e$, $q$ extra roles per list and a TV tolerance. For sufficiently large $R$, one depth $d\ge e$ works for the entire family. For each test let $X$ be its projected edge output.

- The predictor $P_d$ sees the first $d$ reservoir roles on each side and the two projected records toward them. No visible mark uses both distinguished roles.
- The retained observation $U$ can be any finite function of the two **full** records toward the first $d+q$ roles and the array on those roles. It can include all the other edges among the selected roles. The distinguished pair itself stays excluded.

Keeping $U$ and resampling $X$ from its conditional law given $P_d$ changes the joint law by at most $\varepsilon$. Equivalently, the approximating mass at $(a,u)$ is

$$
\sum_{z:U(z)=u} p(z)\Pr[X=a\mid P_d=P_d(z)].
$$

**Where the two Cauchy–Schwarz steps enter.** For a centered atom residual $r$ and bounded full-record tests $f,g$, [FiniteBox](../UniversalClique/FiniteBox.lean) gives

$$
|\mathbb E[rfg]|^2 \le \sqrt{b+1/n}+1/n,
$$

where $b$ bounds the four-edge moment with distinct row and column indices. Each $1/n$ covers the diagonal when duplicating an endpoint. [GridResidual](../UniversalClique/GridResidual.lean) moves the other endpoints into fresh layers. All three other residuals then become readable from the enlarged projected view. The square root of the prediction energy increment bounds $b$.

**Why the record size is allowed to grow.** [RectangleTV](../UniversalClique/RectangleTV.lean) first pays for one endpoint alphabet. A bound fixed at that stage would be inadequate if the alphabet grew with the depth. [GridAdaptive](../UniversalClique/GridAdaptive.lean) allocates a fresh block large enough for each candidate prefix and its $q$ extra roles. [KernelRefinement](../UniversalClique/KernelRefinement.lean) moves the predictor back to the smaller prefix at a cost depending only on the edge alphabet and energy gain. [GridEncode](../UniversalClique/GridEncode.lean) codes a full prefix independently of the total reservoir size.

## What still separates these results from the lower bound?

[The native array guide](NATIVE_ARRAY.md) gives the new joint sampling, disclosure and no-signalling correction estimates. [Native.split_array](../UniversalClique/NativeSplit.lean) applies these estimates to actual native likelihood marks on both branches and the split reference, after forgetting the message. [The split estimate](SPLIT_DECODER.md#exact-resumption-point) now applies to the correlated keys under the split law for a fixed outside count. Its native display and order of choices must still be reconciled with the array estimate. The **same** observation channel must work for both branches and the split reference in [ChannelExtraction](../UniversalClique/ChannelExtraction.lean). It must coordinate the likelihood approximations, outside conditioning and decoder kernels with the order of quantifiers in [PublicTable.Fits](../UniversalClique/PublicTable.lean).
