# Universal clique tests for one-bit secret sharing

**Partial Lean formalization, 15 December 2026.** The proposed superlinear lower bound remains unverified. Lean proves the implication below. The two inputs are definitions of propositions with no proofs supplied in this branch.

```lean
theorem maximum_of_profiles_and_obstruction
    (physical : PhysicalToProfiles) (obstruction : CliqueObstruction) : MaximumGoal
```

[Read the theorem and both physical goals](../UniversalClique/Consequences.lean) · [Inspect the clique obstruction](../UniversalClique/Setup.lean) · [See the audit commands](../CliqueAudit.lean)

## What needs a human check first

1. [Scheme.lean](../UniversalClique/Scheme.lean) defines a deal. Check the fair bit, the view of a coalition, privacy, decoding and the physical cost. The dealer has a countable probability law. Each participant can have a different countable alphabet. Entropies are in bits, possibly infinite. A private view gives the same joint mass with each secret value for every Boolean test of the view. A decoder must be correct at every outcome of positive probability. [Semantics.lean](../UniversalClique/Semantics.lean) proves the equivalent atom and support formulations.
2. [Rule.lean](../UniversalClique/Rule.lean) defines the actual participants and which coalitions qualify. [Padding.lean](../UniversalClique/Padding.lean) defines the family for each size. Check that the labels, counts and access rule match the intended construction. Only data sites, guards, selectors, helpers and the extra participants used for padding enter the cost.
3. [Consequences.lean](../UniversalClique/Consequences.lean) gives the order of quantifiers. The family is fixed first. For **each** integer constant c, **all** sufficiently large n and **every** perfect deal for that family, the desired conclusion is that **some** physical participant has entropy greater than cn bits. The participant may depend on the deal. Integer thresholds suffice to express divergence.
4. [Setup.lean](../UniversalClique/Setup.lean) is the interface between the two open arguments. Check that the same public information and the same keys serve every target. The privacy and decoding tests use one message at a time. Read the two cost tests in `Within` with their full conditioning sets. They bound conditional mutual information averaged over observations, without a pointwise bound at every outcome.

The stronger target `AverageGoal` requires that total entropy exceed $cn^2$ with the same quantifier order. Lean proves `maximum_of_average`. The current targets concern a uniform one-bit secret. This branch makes no claim of a verified runtime bound, bit-string length theorem or lower bound uniform in secret entropy.

## The specific family

A block with parameter $k\ge 2$ has $b=4k$ rows and $L=2^{12k}$ groups. Its size is $N_k=30k\,2^{12k}$. Two guards in a row suffice for access. Otherwise a coalition needs a guard in every row, giving an offset for each row. Each present selector tests its own threshold in both helper banks. At equality in both banks, the two modular label sums choose a group and a subset of rows. At least two of the chosen rows must have their selected data sites present. If both thresholds are met and one is exceeded, that selector grants access immediately.

For intermediate sizes take the largest block that fits. Each additional participant qualifies alone. Restricting a perfect deal to the old participants preserves their access rule and cannot increase total cost. Lean proves the participant count, the proper access structure for sufficiently large sizes and the ratio bound $N_{k+1}\le 6144 N_k$ for $k\ge 2$.

## The two missing proofs

### 1. PhysicalToProfiles

This would convert any sufficiently large block with total entropy at most $cN_k^2$ into one setup on $k$ keys implementing all target cliques, with two entropy profiles that control every required conditional information cost. The real work here is to obtain both profiles for the **same experiment**.

The following parts have proofs.

- [FiniteEntropy](../UniversalClique/FiniteEntropy.lean) removes unused dealer randomness. Finite total share entropy suffices for finite entropy of the joint secret and shares. [Submodularity](../UniversalClique/Submodularity.lean) and [ConditionalTable](../UniversalClique/ConditionalTable.lean) give entropy inequalities for the actual law.
- [Activation](../UniversalClique/Activation.lean), [Extraction](../UniversalClique/Extraction.lean) and [Physical](../UniversalClique/Physical.lean) give a common starting coalition and a pair of extra helpers for each target. The theorem `activation_and_budget` gives the resulting setup and a bound on **average** conditional total correlation over offsets and groups for the same lower helpers. It does not bound the cost at a chosen position.
- [Budget](../UniversalClique/Budget.lean), [SubmodularBudget](../UniversalClique/SubmodularBudget.lean) and [PhysicalBudget](../UniversalClique/PhysicalBudget.lean) prove the data and guard accounting for equation (13). With total cost at most $cN_k^2$, the average is at most $(225/4)c(4k)^2$.
- [Stages](../UniversalClique/Stages.lean) proves the telescoping calculation for equation (12) conditional on its endpoint and probability hypotheses. [Mixture](../UniversalClique/Mixture.lean) and [MixtureCost](../UniversalClique/MixtureCost.lean) prove that a finite public mixture preserves the tests and averages the two information costs. [Prefix](../UniversalClique/Prefix.lean) proves permutation identities. [Setup](../UniversalClique/Setup.lean) proves that the profiles imply the common bound $900c$.

**Still needed.** Construct the randomized nested helper choices with matching endpoint laws, prove the simultaneous success estimate, and link these choices and random prefixes to both profiles in the actual mixed setup. The fixed helper construction by itself does not establish these statements.

### 2. CliqueObstruction

This would rule out, for each fixed $C\ge0$, every sufficiently large setup satisfying both `Implements` and `Within C`. The intermediate setup has finite underlying entropy. The reduction to this case is justified in the conditional final theorem by replacing a low-cost deal with the joint record of its secret and shares.

Some ingredients have proofs with their own explicit hypotheses.

- [KeyCost](../UniversalClique/KeyCost.lean) bounds the information cost after conditioning on the secret.
- [Packing](../UniversalClique/Packing.lean), [Jensen](../UniversalClique/Jensen.lean) and [Relabel](../UniversalClique/Relabel.lean) show how a quadratic budget for a cubic packing forces measurability, given the budget and appropriate symmetries. [Anchor](../UniversalClique/Anchor.lean) and [ProductTests](../UniversalClique/ProductTests.lean) give related implications under explicit swap and moment conditions.
- [RelativeEntropy](../UniversalClique/RelativeEntropy.lean), [Comparison](../UniversalClique/Comparison.lean), [Pinsker](../UniversalClique/Pinsker.lean), [Clipping](../UniversalClique/Clipping.lean) and [ClippingLoss](../UniversalClique/ClippingLoss.lean) handle finite weighted estimates with natural logarithms. [Overlap](../UniversalClique/Overlap.lean) and [ArmEnergy](../UniversalClique/ArmEnergy.lean) handle parts of the comparison of the two secret values.

**Still needed.** Build the limiting experiment from arbitrary bounded-cost setups, justify its symmetries, conditioning, information budgets and transfer of privacy and recovery. Prove the full two-branch contradiction, including approximation and the upper bound for disjoint merges. The individual analytic lemmas have yet to be connected to the setup. This is the larger mathematical uncertainty.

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

The script performs a clean project build, prints the statements, enforces the axiom allowlist and replays both roots and their imports in fresh environments with Lean's kernel. The logs go to `.verification/`. A passing check verifies the declarations as written. It does not discharge a theorem's arguments. In particular, both open propositions are printed by the audit and remain visible in the final theorem signature. A complete proof would supply a term of type `MaximumGoal` without these arguments.

This is an AI-assisted research checkpoint. The human review and release records for the bounded-arity result do not cover this branch's new mathematics.
