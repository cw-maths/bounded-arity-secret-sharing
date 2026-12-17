# Universal clique tests for one-bit secret sharing

**Closed Lean proofs, 17 December 2026.** For the fixed family below and every natural number $c$, all sufficiently large $n$ have the following property. Every perfect sharing of a fair bit among the $n$ participants has

- total share entropy greater than $cn^2$ bits, so the average exceeds $cn$ bits, and
- at least one participant whose share entropy exceeds $cn$ bits.

[LowerBound.lean](../UniversalClique/LowerBound.lean) proves both statements in the namespace `UniversalClique`.

```lean
theorem averageLowerBound : AverageGoal := average_of_obstruction cliqueObstruction
theorem maximumLowerBound : MaximumGoal := maximum_of_average averageLowerBound
```

[The audit](../CliqueAudit.lean) checks these proofs against the expanded quantifiers at the end of the file. The original goal definitions are unchanged. Earlier comments such as “OPEN GOAL” in the statement files describe the status when those files were written.

A [second family](JOINT_ENTROPY.md) uses the average bound to force superquadratic joint share entropy and dealer randomness.

## What needs a human check first

1. [Scheme.lean](../UniversalClique/Scheme.lean) defines a deal. Check the fair bit, the view of a coalition, privacy, decoding and the physical cost. The dealer has a countable probability law. Each participant can have a different countable alphabet. Entropies are in bits, possibly infinite. A private view gives the same joint mass with each secret value for every Boolean test of the view. A decoder must be correct at every outcome of positive probability. [Semantics.lean](../UniversalClique/Semantics.lean) proves the equivalent atom and support formulations.
2. [Rule.lean](../UniversalClique/Rule.lean) defines the actual participants and which coalitions qualify. [Padding.lean](../UniversalClique/Padding.lean) defines the family for each size. Check that the labels, counts and access rule match the intended construction. Only data sites, guards, selectors, helpers and the extra participants used for padding enter the cost.
3. [Consequences.lean](../UniversalClique/Consequences.lean) gives the order of quantifiers. The family is fixed first. For **each** integer constant c, **all** sufficiently large n and **every** perfect deal for that family, the desired conclusion is that **some** physical participant has entropy greater than cn bits. The participant may depend on the deal. Integer thresholds suffice to express divergence.
4. [Setup.lean](../UniversalClique/Setup.lean) states the intermediate obstruction proved in [LowerBound.lean](../UniversalClique/LowerBound.lean). Check that the same public information and the same keys serve every target. The privacy and decoding tests use one message at a time. Read the two cost tests in `Within` with their full conditioning sets. They bound conditional mutual information averaged over observations, without a pointwise bound at every outcome.

The stronger theorem proves that total entropy exceed $cn^2$ with the same quantifier order. Lean proves `maximum_of_average`. The theorems concern a uniform one-bit secret. This branch makes no claim of a verified runtime bound, bit-string length theorem or lower bound uniform in secret entropy.

For a first review, items 1–3 suffice to assess whether the formal statements capture the intended result. Item 4 starts the review of the proof.

## The specific family

A block with parameter $k\ge 2$ has $b=4k$ rows and $L=2^{12k}$ groups. Its size is $N_k=30k\,2^{12k}$. Two guards in a row suffice for access. Otherwise a coalition needs a guard in every row, giving an offset for each row. Each present selector tests its own threshold in both helper banks. At equality in both banks, the two modular label sums choose a group and a subset of rows. At least two of the chosen rows must have their selected data sites present. If both thresholds are met and one is exceeded, that selector grants access immediately.

For intermediate sizes take the largest block that fits. Each additional participant qualifies alone. Restricting a perfect deal to the old participants preserves their access rule and cannot increase total cost. Lean proves the participant count, the proper access structure for sufficiently large sizes and the ratio bound $N_{k+1}\le 6144 N_k$ for $k\ge 2$.

## How the proof fits together

1. [The physical reduction](../UniversalClique/PhysicalReduction.lean) turns a low-cost deal on a large block into a single setup that implements all clique tests. The price is at most $900c$ for a block with total entropy at most $cN_k^2$.
2. [The finite transfer](FINITE_TRANSFER.md) takes a bounded-price setup and produces an approximation on any fixed number of sites, with arbitrarily small errors once there are enough keys. [The common experiment and its channel](SPLIT_DECODER.md#closing-the-transfer) supply the last step of this construction.
3. [The finite array obstruction](FINITE_ARRAY.md) excludes such approximations for a suitable site count and sufficiently small errors. This proves `cliqueObstruction`. [The physical implications](../UniversalClique/Consequences.lean) then give the total and individual bounds, including padding.

The proof uses finite approximations for the transfer. It does not require a separate verification of any infinite limiting representation.

## What Lean proves about the physical construction

### A single distribution works for all targets

[MessageBudget.lean](../UniversalClique/MessageBudget.lean) isolates a sufficient form of equation (12). This is a question about finite sets and a probability distribution over choices of participants. There are no secret-sharing axioms or limiting distributions in this statement.

For each sufficiently large block, choose **one** finite distribution over helper plans. Each [plan](../UniversalClique/Experiment.lean) gives the stage, a lower helper set in each bank and a pair of fresh helpers for each address. Publicly sample a plan and independently sample the offsets and group uniformly. Let H be any normalized monotone submodular function on physical coalitions whose singleton values sum to at most $c N_k^2$.

For each key, measure how much the requested helper pair reduces the marginal contribution of that key to H given the public coalition and earlier keys. Average over the public choices. The required bound on the sum of these averages is $225(4k)c$ for **every ordering of the keys**, even when a **different target** is specified at each step. For entropy this charge equals the conditional mutual information with the message. Lean proves this identity in `messageCost_eq_price`.

The theorem [`message_budget`](../UniversalClique/PhysicalReduction.lean) proves this statement. Its proof uses one success event for the entire sequence of stages.

1. [Sample](../UniversalClique/Sample.lean), [Occupancy](../UniversalClique/Occupancy.lean) and [LevelSize](../UniversalClique/LevelSize.lean) use one label per stage per bank. Keep a sample when every label occurs fewer times in its bank than the depth. At least half of the samples pass. This gives enough room to add the requested helpers at every stage.
2. [Shuffle](../UniversalClique/Shuffle.lean) and [WalkPlan](../UniversalClique/WalkPlan.lean) give the plan for a successful sample. Changing the current label permutes the whole sample space. This puts each requested observation between the common lower endpoint and a matched upper endpoint.
3. [WalkCharge](../UniversalClique/WalkCharge.lean) uses diminishing returns and sums over the full sample space. Reindexing cancels the target-dependent permutation. [WalkTelescope](../UniversalClique/WalkTelescope.lean) then sums over keys, groups and stages. [WalkAverage](../UniversalClique/WalkAverage.lean) and [WalkCombine](../UniversalClique/WalkCombine.lean) restore the denominator for the successful samples.

### Applying the budget to a deal

The theorem `physical_to_profiles` combines `message_budget` and `profiles_of_message_budget`. Here is how these results connect to the physical scheme.

- [FiniteEntropy](../UniversalClique/FiniteEntropy.lean) allows the physical theorem to remove unused dealer randomness. Finite total share entropy suffices for finite entropy of the joint secret and shares. [Submodularity](../UniversalClique/Submodularity.lean) and [ConditionalTable](../UniversalClique/ConditionalTable.lean) supply the set-function hypotheses for the actual law.
- [Banks](../UniversalClique/Banks.lean), [SelectedData](../UniversalClique/SelectedData.lean) and [Experiment](../UniversalClique/Experiment.lean) verify the privacy and recovery tests for **any** public mixture of valid plans, allowing separate lower sets in the two banks. [Mixture](../UniversalClique/Mixture.lean), [MixtureCost](../UniversalClique/MixtureCost.lean) and [PhysicalProfile](../UniversalClique/PhysicalProfile.lean) prove the exact averaging identities.
- [Budget](../UniversalClique/Budget.lean), [SubmodularBudget](../UniversalClique/SubmodularBudget.lean) and [PhysicalBudget](../UniversalClique/PhysicalBudget.lean) prove the data and guard accounting for equation (13). The theorem `experiment_tc` applies it to that same mixture. Its conditional total correlation is at most $(225/4)c(4k)^2$.
- [Rekey](../UniversalClique/Rekey.lean), [Prefix](../UniversalClique/Prefix.lean), [PermutationPrice](../UniversalClique/PermutationPrice.lean), [WideProfile](../UniversalClique/WideProfile.lean) and [Reduction](../UniversalClique/Reduction.lean) implement the random prefix. Publicly reveal the first r keys of a random permutation for r uniform from 0 through k−1. Retain the next k. The theorem `reduce_to_profiles` constructs one setup satisfying **both** bounds. [Setup](../UniversalClique/Setup.lean) converts them to the common price $900c$.

## Why the clique obstruction applies

[CliqueObstruction](../UniversalClique/Setup.lean) rules out, for each fixed $C\ge0$, every sufficiently large setup satisfying both `Implements` and `Within C`. Before any message, all the keys together with public data $Z$ must reveal nothing about the secret. For each target set $T$ of at least two keys, there is a message $M_T$. With $Z$ and this message, every pair in $T$ recovers the bit, while any one key in $T$ together with all outsiders still reveals nothing. For all allowed conditioning sets $A$ we ask whether both inequalities can hold

```math
I(Y_i;Y_j\mid Z,Y_A)\le C, \qquad I(Y_i;M_T\mid Z,Y_A)\le C.
```

Here $A$ excludes the displayed keys. The first test is for distinct keys. The second includes keys outside $T$. The intermediate setup has finite underlying entropy. The reduction to this case is justified in the physical theorem by replacing a low-cost deal with the joint record of its secret and shares.

Some ingredients have proofs with their own explicit hypotheses.

- [KeyCost](../UniversalClique/KeyCost.lean) bounds the information cost after conditioning on the secret. [KeyCorrelation](../UniversalClique/KeyCorrelation.lean) bounds the conditional total correlation of a set of keys and combines it with the message bound.
- [Packing](../UniversalClique/Packing.lean), [Jensen](../UniversalClique/Jensen.lean) and [Relabel](../UniversalClique/Relabel.lean) show how a quadratic budget for a cubic packing forces measurability, given the budget and appropriate symmetries. [Anchor](../UniversalClique/Anchor.lean) and [ProductTests](../UniversalClique/ProductTests.lean) give related implications under explicit swap and moment conditions.
- [RelativeEntropy](../UniversalClique/RelativeEntropy.lean), [Comparison](../UniversalClique/Comparison.lean), [Pinsker](../UniversalClique/Pinsker.lean), [Clipping](../UniversalClique/Clipping.lean) and [ClippingLoss](../UniversalClique/ClippingLoss.lean) handle finite weighted estimates with natural logarithms. [Overlap](../UniversalClique/Overlap.lean) and [ArmEnergy](../UniversalClique/ArmEnergy.lean) handle parts of the comparison of the two secret values.

### Finite approximation of the native likelihoods

[NativeScores.lean](../UniversalClique/NativeScores.lean) proves **approximate_native**, a finite substitute for the measurability conclusion of (6). Under explicit conditions on a pair of finite laws, higher-order likelihoods can be approximated in reference mean absolute error using rounded observations involving at most two ordinary keys and any number of the designated synthetic keys. The number of roles and the rounding grid are chosen before the laws. [The score guide](FINITE_SCORES.md) explains the hypotheses and the product test. [SetupScores.lean](../UniversalClique/SetupScores.lean) derives these hypotheses for a finite compression of any bounded-price setup.

### The finite two-branch obstruction

[FiniteArray.lean](../UniversalClique/FiniteArray.lean) starts with independent vertices, conditionally independent edges with the two required arm marginals and arbitrary changes of measure. Lean proves that exact singleton privacy and perfect pair decoding force superlinear total divergence. The [finite array review guide](FINITE_ARRAY.md) explains what the sites see, the quantifiers, and the stronger error-tolerant result. The [merged history guide](MERGED_HISTORIES.md) explains the proof.

### Finite decoder and projected-edge factorizations

[Replica.product_decoder](../UniversalClique/DecoderFactor.lean) gives a joint total-variation bound for the two local decoder layers in (7). [Grid.sampled_records](../UniversalClique/GridFactor.lean) gives the projected-edge bound for (11) with full endpoint records and additional outside roles. [The factorization guide](FINITE_FACTORIZATION.md) explains the quantifiers, the two different laws and the limits of these results.

[Native.split_array](../UniversalClique/NativeSplit.lean) now proves the native approximation for rounded likelihoods of the actual keys. It uses the same [outside channel](../UniversalClique/NativeChannel.lean) for both secret branches and the split reference. [channel_private](../UniversalClique/NativeExtendedPrivacy.lean) gives exact singleton privacy with the original message. [channel_decodes](../UniversalClique/NativeDecoder.lean) bounds the pair error with the original keys. The [native array guide](NATIVE_ARRAY.md) explains which observations these results use.

[FiniteSetup.physical_split_decoder](../UniversalClique/SplitPhysicalTests.lean) now gives finite comparisons for (7) under the split law, for any fixed number of outside keys and at least three ordinary positions in total. [JointOn.combined](../UniversalClique/JointDecoderBound.lean) bounds the joint error of the public probes and both local decoder layers. See the [split decoder guide](SPLIT_DECODER.md) for the order of choices and the tests read by each kernel.

[Native.physical_decoder_window](../UniversalClique/NativeStableDecoding.lean) bounds the simultaneous decoding error in each actual branch after replacing answers flagged by changes in pair or site predictions. [The search budget](SPLIT_DECODER.md#stability-in-the-actual-secret-branches) is independent of the outside count. The bound applies to product predictors whose observations omit outside zero keys. [Selective.repair_tv](../UniversalClique/SelectiveDecoder.lean) controls the joint TV cost of discarding extra site histories in a two-stage model at a fixed base observation.

[Native.stable_split](../UniversalClique/StableSplit.lean) now selects the split and actual-branch probe depths together **for a fixed outside count**. The [product predictors](../UniversalClique/PhysicalPredictors.lean) match on the native target experiment. [The joint split bound](../UniversalClique/JointDecoderRepair.lean) charges $2\varepsilon+(m+\binom m2)\tau$ in TV for $m$ targets. With two-way prefix histories and local coarse product versions, [actual_repair_error](../UniversalClique/ActualRepair.lean) bounds the probability of any incorrect repaired pair by $2\delta+2\varepsilon$ per branch. [The proof guide](SPLIT_DECODER.md#common-depths-and-the-two-repair-bounds) explains the hypotheses of each comparison.

[outside_layout](../UniversalClique/OutsideLayout.lean) matches the real outsiders of both prefixes, and [channel_ref_decoder](../UniversalClique/OutsideDecoder.lean) proves exact equality of the physical and replica marginals for the joint retained observations. [channel_ref_repair](../UniversalClique/ChannelRepair.lean) therefore applies the split TV estimate directly to the physical channel. The retained panel omits unused zero copies. [split_refined_intervals](../UniversalClique/SplitDecoder.lean) allows finer native marks with the same probe bound whenever they recover the original rounding pointwise.

[short_private](../UniversalClique/TableLocal.lean) proves local readout of the short predictors on the array. [pair_search and site_search](../UniversalClique/TableDrift.lean) choose them before fixing the slots. The actual-branch estimates apply at later common placements for refinements satisfying the readout and version conditions.

[repair_reads](../UniversalClique/TableRefinement.lean) proves that the fine repair inputs recover the short predictors with outside zero copies hidden. [fine_input](../UniversalClique/TableFineInput.lean) bounds the resources for the upper observation in both comparisons.

[finite_common](../UniversalClique/TableThreshold.lean) gives a uniform finite threshold from bounded cost and accuracy. [Common](../UniversalClique/TableCommon.lean) and [Matched](../UniversalClique/TableMatch.lean) specify exactly which estimates hold at one placement. [Candidate.implement](../UniversalClique/TableImplement.lean) gives local functions on arbitrary replacement histories. [actual_error](../UniversalClique/TableActual.lean) bounds the whole-table error by $2\delta+2\varepsilon$ per branch under the matched hypotheses. [site_privacy](../UniversalClique/TableSitePrivacy.lean) gives exact singleton privacy of the joint inputs used to decide site redraws.

[Private tables](SPLIT_DECODER.md#private-tables-and-the-common-channel) now implement the two local draws in vertices and labels. [channel_distance](../UniversalClique/LocalChannel.lean) bounds the joint reference discrepancy after projection and encoding by twice the repair discrepancy plus the array approximation error. [LocalDraw.privacy and error](../UniversalClique/LocalPrivacy.lean) control the actual laws at a fixed public value.

[The normalized channel](SPLIT_DECODER.md#closing-the-transfer) uses that same public value for both branches and the reference. [LowerBound.lean](../UniversalClique/LowerBound.lean) proves `channelExtraction`, then `finiteTransfer` and `cliqueObstruction`, with no additional hypotheses. The [transfer guide](FINITE_TRANSFER.md) describes the comparison for (8) and the selection of one public value.

## Reproduce the checks

Use the repository's pinned Lean toolchain and Mathlib revision. After downloading dependencies, a focused check is

```sh
lake exe cache get
lake --wfail build UniversalClique
lake env lean -DwarningAsError=true CliqueAudit.lean
```

The complete check for both libraries is

```sh
bash scripts/verify.sh --fresh-build
```

The script performs a clean project build, prints the statements, enforces the axiom allowlist and replays both roots and their imports in fresh environments with Lean's kernel. The logs go to `.verification/`. [CliqueAudit.lean](../CliqueAudit.lean) checks the types and axioms of each link through `maximumLowerBound`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Fresh replay uses the same Lean kernel in a new environment.

This is an AI-assisted proof. Human review of how the definitions capture the intended mathematics is a separate step. The review and release records for the bounded-arity result cover only that earlier result.
