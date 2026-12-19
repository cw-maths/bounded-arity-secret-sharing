module

public import BoundedArity.Band.LargeField
public import BoundedArity.Band.Ceiling
public import BoundedArity.Band.TypicalReduction
public import BoundedArity.Band.BitModel

/-! Public endpoints of the bounded-width and almost-all theorems.
The counting theorem enters only as a visible argument of the asymptotic results. -/

@[expose] public section

namespace BoundedArity.Band

open Filter
open scoped Topology

universe v
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {Γ : AccessStructure P} {r lo hi : ℕ}

theorem band_models_over (K : Type*) [Field K] (hband : OnBand Γ lo hi)
    (hcard : (unionBudget r : ℕ∞) < ENat.card K) : ModelsOver K Γ r lo hi := by
  intro k hk groups
  exact localModel_largeField groups hband (by simpa using hk) hcard

theorem band_large_finite_models (hband : OnBand Γ lo hi) :
    LargeFiniteModels Γ r lo hi := fun K _ _ hcard => band_models_over K hband hcard

/-- The very same explicit table works before fields, inequalities, and groupings are chosen. -/
theorem band_witness (hr : 3 ≤ r) (hband : OnBand Γ lo hi) :
    FiniteFeasibleAtArity r Γ (realTable Γ r lo hi) ∧
    (∀ (K : Type v) [Field K], RankConstraintsAtArity K r (realTable Γ r lo hi)) ∧
    maxShare (realTable Γ r lo hi) ≤ (ceiling r (hi-lo) : ℝ) :=
  ⟨finiteFeasible_of_large_models hr hband.lower_pos (band_large_finite_models hband),
    fun K _ => rankConstraints_of_large_models K (band_large_finite_models hband)
      (band_models_over K hband),
    realTable_maxShare_le Γ r lo hi hband.lower_pos⟩

/-- The paper's finite-alphabet relaxation: Theorem 1.2. -/
theorem band_ceiling (hr : 3 ≤ r) (hband : OnBand Γ lo hi) :
    finiteRelaxationValue r Γ ≤ (ceiling r (hi-lo) : ℝ) :=
  finite_ceiling_of_large_models hr hband.lower_pos (band_large_finite_models hband)

/-- Compatibility with the countable-alphabet relaxation of the linear-ceiling project. -/
theorem band_countable_ceiling (hr : 3 ≤ r) (hband : OnBand Γ lo hi) :
    relaxationValue r Γ ≤ (ceiling r (hi-lo) : ℝ) :=
  countable_ceiling_of_large_models hr hband.lower_pos (band_large_finite_models hband)

/-- Arity below three uses the same witness as the arity-three relaxation. -/
theorem band_ceiling_any_arity (r : ℕ) (hband : OnBand Γ lo hi) :
    finiteRelaxationValue r Γ ≤ (ceiling (max 3 r) (hi-lo) : ℝ) := by
  let t := max 3 r
  have htop := finiteFeasible_of_large_models (r := t) (le_max_left 3 r)
    hband.lower_pos (band_large_finite_models hband)
  have hsmall : FiniteFeasibleAtArity r Γ (realTable Γ t lo hi) :=
    ⟨htop.1, htop.2.1, fun k hk => htop.2.2 k (hk.trans (le_max_right 3 r))⟩
  exact hsmall.finiteRelaxationValue_le.trans (realTable_maxShare_le Γ t lo hi hband.lower_pos)

theorem band_rank_ceilings (K : Type*) [Field K] (hr : 3 ≤ r) (hband : OnBand Γ lo hi) :
    finiteRankRelaxationValue K r Γ ≤ (ceiling r (hi-lo) : ℝ) ∧
      rankRelaxationValue K r Γ ≤ (ceiling r (hi-lo) : ℝ) :=
  rank_ceilings_of_large_models K hr hband.lower_pos (band_large_finite_models hband)
    (band_models_over K hband)

theorem almost_all_ceiling_by_parity (r : ℕ) (hr : 3 ≤ r) (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling r (typicalWidth n) : ℝ))) atTop (𝓝 1) :=
  typical_ceiling_of_inputs r hK (fun _ _ _ _ hband => band_ceiling hr hband)

/-- Theorem 1.1, with Korshunov's counting theorem given explicitly as an input. -/
theorem almost_all_ceiling (r : ℕ) (hr : 3 ≤ r) (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling r 3 : ℝ))) atTop (𝓝 1) :=
  typical_uniform_ceiling_of_inputs r hK (fun _ _ _ _ hband => band_ceiling hr hband)

theorem almost_all_any_arity (r : ℕ) (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling (max 3 r) (typicalWidth n) : ℝ)))
      atTop (𝓝 1) := by
  apply populationFraction_tendsto_one_of_implication hK
  intro n Γ hband
  simpa [typicalUpper] using band_ceiling_any_arity r hband

/-- The typical band suffices for every prescribed field simultaneously. -/
theorem almost_all_rank_ceilings (r : ℕ) (hr : 3 ≤ r) (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      ∀ (K : Type v) [Field K],
        finiteRankRelaxationValue K r Γ ≤ (ceiling r (typicalWidth n) : ℝ)))
      atTop (𝓝 1) := by
  apply populationFraction_tendsto_one_of_implication hK
  intro n Γ hband K _
  simpa [typicalUpper] using (band_rank_ceilings K hr hband).1

/-- The separate one-bit table of Corollary 5.1. Only the physical part is scaled. -/
theorem band_bit_model (K : Type*) [Field K] {G : Type*} [Fintype G] [DecidableEq G]
    (hband : OnBand Γ lo hi) (groups : G → Finset P) (hk : Fintype.card G ≤ r) :
    BitModel K Γ r lo hi groups := by
  cases finite_or_infinite K with
  | inl hf =>
    let : Finite K := hf
    exact finite_bitModel_of_large_fields K (fun L _ _ hL =>
      localModel_largeField groups hband hk hL)
  | inr hinf =>
    let : Infinite K := hinf
    exact bitModel_of_copies (localModel_largeField groups hband hk (by simp))

theorem band_bit_grouped_ranks (K : Type*) [Field K] (hband : OnBand Γ lo hi)
    (k : ℕ) (hk : k ≤ r) (A : Fin k → Finset (Option P)) :
    LinearRankRealizes K (groupProjection (bitTable Γ r lo hi) A) :=
  BitModel.groupedRanks A (band_bit_model K hband _ (by simpa using hk))

theorem band_bit_entropy (hband : OnBand Γ lo hi) (k : ℕ) (hk : k ≤ r)
    (A : Fin k → Finset (Option P)) :
    IsFiniteEntropyTable.{0,0} (fun I => ((groupProjection (bitTable Γ r lo hi) A I : ℕ) : ℝ)) :=
  BitModel.exactEntropy A (band_bit_model (ZMod 2) hband _ (by simpa using hk))

theorem bit_singleton_le (Γ : AccessStructure P) (r lo hi : ℕ)
    (hlo : 1 ≤ lo) (p : P) :
    bitTable Γ r lo hi {some p} ≤ (r+1) * ceiling r (hi-lo) := by
  simpa [bitTable] using Nat.mul_le_mul_left (r+1) (profile_singleton_le r lo hi hlo)

end BoundedArity.Band
