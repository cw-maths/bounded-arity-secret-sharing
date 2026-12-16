# From physical shares to finite experiments

[Physical goals](UNIVERSAL_CLIQUE.md) · [Likelihood approximation](FINITE_SCORES.md) · [Array obstruction](FINITE_ARRAY.md)

**Proved.** [physical_scores](../UniversalClique/PhysicalScores.lean) starts from a low-cost perfect deal on one of the physical blocks. It produces a single finite setup with exact privacy, arbitrarily accurate decoding, finite predictors of the native likelihoods, and linear information cost for every target set even with outside observations.

**Open.** [ChannelExtraction](../UniversalClique/ChannelExtraction.lean) asks for a common randomized map from these finite experiments to the arrays in the obstruction. Lean proves that constructing it suffices for both physical goals. The map must preserve the tests while producing the required approximate reference law. This remains a substantial mathematical step.

## A short path through the statements

### 1. Which observations survive compression?

[FiniteSetup.Accurate](../UniversalClique/FiniteSetup.lean) describes a law on the secret bit, public observation, all keys and all messages. The bit stays fair. All keys together with the public observation remain private. One target key together with the message, public observation and *all* outsiders remains private. Every target pair uses its two keys, the same public observation and that target's message. A common good event certifies simultaneous decoding. Decoders cannot see the event or the secret.

[Compression.finite_setup](../UniversalClique/CompressSetup.lean) proves that any setup satisfying the original hypotheses and having price $C$ yields such a finite setup for every $\delta>0$. The good event has probability at least $1-\delta$. Every price is at most $C+2\delta$ bits.

The proof chooses a finite set of dealer outcomes whose complement has both probability and total entropy contribution at most $\delta$. For each observable separately, retain each value seen on this set and use one extra symbol for every other value. This is deterministic postprocessing, so every original private view stays private. Any recorded value seen on the finite set has exactly its original preimage. This applies to tuples too. [EntropyCore](../UniversalClique/EntropyCore.lean) shows that each observed entropy decreases by at most the entropy of the omitted atoms. In the four-entropy formula for conditional mutual information only the two subtracted terms can raise the price. No uniform bound on the size of this finite alphabet is needed.

### 2. Why does the likelihood theorem now apply?

Fix $t\ge 3$, a price bound and a prediction error. [design_for_keys](../UniversalClique/SetupScores.lean) chooses the roles and the finite rounding grid before the number of keys or key alphabet is known. [sampled_native](../UniversalClique/SampledExperiment.lean) constructs the two laws used by the [finite substitute for (6)](FINITE_SCORES.md).

- Sample an injection of the roles into the keys uniformly and include it in the public tag. Relabeling the roles permutes these injections. This supplies symmetry even for highly asymmetric key distributions.
- The native distribution uses the actual joint keys. The reference draws the individual keys independently given the public observation. [ProbeProduct](../UniversalClique/ProbeProduct.lean) proves the common conditional prediction identity by swapping coordinates between two independent draws.
- For a selected set, [ProductDivergence](../UniversalClique/ProductDivergence.lean) identifies the divergence from the product reference with conditional total correlation. [RawCorrelation](../UniversalClique/RawCorrelation.lean) applies the setup price bound and converts bits to nats. [TagScores](../UniversalClique/TagScores.lean) averages over injections.

The likelihood being predicted is the one for the compressed keys. The approximation error is measured under the product reference. The number of synthetic roles and the rounding grid can be fixed independently of $\delta\le 1/2$ by using a slack of one bit in the price.

### 3. Which reference works for both secret values?

Read [OutsideKeys](../UniversalClique/OutsideKeys.lean) and [OutsideComparison](../UniversalClique/OutsideComparison.lean). Fix any target set $T$ of size $m\ge 2$ and any disjoint outside set $B$. Write $X=Y_T$, $M=M_T$ and $Z'=(Z,Y_B)$. Let $Q_s$ be the joint law of $(X,M,Z')$ given $S=s$. Form the comparison from the unconditional law by taking

$$
P(x,a,z)=\frac{\Pr[X=x,Z'=z]\Pr[M=a,Z'=z]}{\Pr[Z'=z]},
$$

with zero mass on null contexts. The two branches and the comparison have identical $(X,Z')$ marginals and identical $(M,Z')$ marginals. Singleton privacy for $(Y_i,M,Z')$ holds between the two branches. Both branches use the same pair decoder, with error at most $2\delta$ in each branch.

For a finite setup of price $C'$ the verified cost bound in nats is

$$
D(Q_0\Vert P)+D(Q_1\Vert P)\le 2\ln(2)(C'm+1).
$$

This is the finite comparison in (8). [ConditionalProduct](../UniversalClique/ConditionalProduct.lean) computes the divergence for the two coordinates $X$ and $(S,M)$ given $Z'$. Privacy of $(M,Z')$ and fairness give the same comparison in both branches by [SplitBranches](../UniversalClique/SplitBranches.lean). Adding the bit to the message costs at most one bit.

### 4. What would finish the proof?

[OutsideChannel](../UniversalClique/OutsideChannel.lean) permits a hidden random choice of $T,B$ and a channel depending on that choice. Its inputs are the triple above. The same channel is applied to both branches and to the comparison. It may generate further randomness and forget some inputs. [MixChannel](../UniversalClique/MixChannel.lean) bounds the output divergences even when the hidden index changes the input alphabet.

The open construction must output a common public value and a finite array. [PublicTable.Fits](../UniversalClique/PublicTable.lean) specifies three requirements.

- At each retained public value the mean singleton total variation between the branches is at most $1/8$.
- The public average of the sum of the two mean pair errors is at most $\varepsilon/4$.
- The public average of the total variation from the comparison array to the required independent-vertex and conditionally independent-edge model is at most $\eta/4$. Its edge arms must satisfy the two no-signalling conditions.

[PublicSelection](../UniversalClique/PublicSelection.lean) then fixes one public value satisfying the required bounds simultaneously. [transfer_of_channels](../UniversalClique/ChannelExtraction.lean) proves the original finite transfer implication with array price $8(C+2)$ for an original setup of price $C$. This handles the information accounting and the change from countable to finite records.

### 5. Which factorizations are now available?

[The factorization guide](FINITE_FACTORIZATION.md) describes finite versions of the two decoder layers in (7) and the projected-edge estimate in (11). Lean proves a joint TV bound for the site and pair decoder outputs under product replica sampling. Under uniform sampling of physical roles, a single depth gives the projected-edge TV estimates for a prescribed finite family of tests, with both full endpoint records retained.

[The native array guide](NATIVE_ARRAY.md) describes how to correct both no-signalling identities exactly once the local prediction errors are controlled. [Native.split_array](../UniversalClique/NativeSplit.lean) now gives exact no-signalling kernels and arbitrary TV accuracy on the native marginal of a common outside channel. The [split decoder estimate](SPLIT_DECODER.md) proves both comparisons of (7) for a fixed outside count. The [resumption point](SPLIT_DECODER.md#exact-resumption-point) describes the outstanding compatibility of the panel and sample sizes. The tolerance $\eta$ is chosen before the number of keys grows and may be arbitrarily small.
