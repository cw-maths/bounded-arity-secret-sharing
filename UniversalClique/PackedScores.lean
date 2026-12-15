module

public import UniversalClique.FiniteSwap
public import UniversalClique.FiniteProductTest
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A product test from small gains in prediction energy

At one common refinement stage, use a separate swap for each factor.
The number of factors is fixed before choosing the stage. A small
enough gain makes the mean of the entire product at most two.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy

variable {Ω I Y : Type} [Fintype Ω] (p : Ω → ℝ) (X : I → Ω → ℝ)
  (h : I → ℕ → Ω → Y) (S : Finset I)

def residual (i : I) (d : ℕ) (z : Ω) := X i z - pred p (X i) (h i d) z

theorem energy_bounds (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hX : ∀ i ∈ S, ∀ z, 0 ≤ X i z ∧ X i z ≤ 1)
    (i : I) (hi : i ∈ S) (d : ℕ) : 0 ≤ energy p (X i) (h i d) ∧ energy p (X i) (h i d) ≤ 1 := by
  refine ⟨sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _), le_trans ?_ hp1.le⟩
  refine sum_le_sum fun z _ => mul_le_of_le_one_right (hp z) ?_
  obtain ⟨hn,hu⟩ := pred_bounds p (X i) (h i d) hp (hX i hi) z
  nlinarith

theorem energy_mono (hp : ∀ z, 0 ≤ p z) (hr : ∀ i d, Reads (h i (d+1)) (h i d))
    (i : I) (d : ℕ) : energy p (X i) (h i d) ≤ energy p (X i) (h i (d+1)) := by
  rw [← sub_nonneg, ← step _ _ _ _ hp (hr i d)]
  exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)

/-- The swap fixes one score and its predictors while making the other
scores and their predictors readable from the enlarged observation. -/
def Swaps (d : ℕ) : Prop :=
  ∀ i ∈ S, ∃ σ : Ω ≃ Ω, (∀ z, p (σ z) = p z) ∧
    (∀ z, X i (σ z) = X i z) ∧ (∀ z, h i d (σ z) = h i d z) ∧
      ∀ j ∈ S, i ≠ j → Reads (h i (d+1)) (X j ∘ σ) ∧ Reads (h i (d+1)) (h j d ∘ σ)

theorem packed_gain (q : Ω → ℝ) (d : ℕ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (hdom : ∀ z, 0 < q z → 0 < p z)
    (hX : ∀ i ∈ S, ∀ z, 0 ≤ X i z ∧ X i z ≤ 1)
    (hr : ∀ i d, Reads (h i (d+1)) (h i d)) (hs : Swaps p X h S d)
    (he : ∀ i ∈ S, (S.card : ℝ) * 2^S.card *
      Real.sqrt (energy p (X i) (h i (d+1)) - energy p (X i) (h i d)) ≤ 1)
    {δ : ℝ} (hδ : ∀ i ∈ S, δ ≤ ∑ z, q z * residual p X h i d z) :
    (S.card : ℝ) * (c * δ - 2*c^2) ≤ kl q p + 1 := by
  let u := fun i => residual p X h i d
  have hu (i : I) (hi : i ∈ S) (z : Ω) : |u i z| ≤ 1 := by
    obtain ⟨ha,hb⟩ := pred_bounds p _ (h i d) hp (hX i hi) z
    obtain ⟨hx,hy⟩ := hX i hi z
    unfold u residual
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine test_bound p q S u hc hc' hp hq hdom hq1 hu hδ ?_
  refine (product_bound p u S (E := (S.card : ℝ)⁻¹) hp1 hc hc' ?_).trans ?_
  · intro i hi T hT hiT
    obtain ⟨σ,hpσ,hxσ,hhσ,hg⟩ := hs i hi
    let g := fun z => ∏ j ∈ T, (1 + c * u j z)
    have read : Reads (h i (d+1)) (g ∘ σ) := by
      intro x y hxy
      refine prod_congr rfl fun j hj => ?_
      obtain ⟨hsx,hsh⟩ := hg j (hT hj) (fun e => hiT (e.symm ▸ hj))
      have ex : X j (σ x) = X j (σ y) := hsx x y hxy
      have em := reads_pred p (X j) (h j d) (σ x) (σ y) (hsh x y hxy)
      simp only [u, residual, ex, em]
    have hb (z : Ω) : |g z| ≤ (2 : ℝ)^S.card := by
      unfold g
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _j ∈ T, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
          have hz := hu j (hT hj) z
          refine (abs_add_le _ _).trans ?_
          rw [abs_one,abs_mul,abs_of_pos hc]
          nlinarith
        _ ≤ _ := by
          rw [prod_const]
          exact pow_le_pow_right₀ (by norm_num) (card_le_card hT)
    refine (swap_bound p _ _ _ g σ hp hp1 hpσ hxσ hhσ read (hr i d) hb (by positivity)).trans ?_
    have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    rw [← one_div, le_div_iff₀ hn, mul_comm _ (S.card : ℝ), ← mul_assoc]
    exact he i hi
  · linarith [show (S.card : ℝ) * (S.card : ℝ)⁻¹ ≤ 1 from mul_inv_le_one]

end UniversalClique.FiniteScore
