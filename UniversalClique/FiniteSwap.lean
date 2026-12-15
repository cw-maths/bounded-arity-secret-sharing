module

public import UniversalClique.FiniteScore
public import Mathlib.Analysis.Real.Sqrt

/-!
# Swapping a test into a finer observation

A symmetry can move the test into an enlarged observation while fixing
both the score and its current predictor. The increase in prediction
energy pays for the residual correlation. An induction then bounds
a product of perturbations of the constant test.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

variable {Ω Y Z I : Type*} [Fintype Ω]

/-- A test read from the finer observation can only see the difference
between the two predictors. -/
theorem refined_bound (p X : Ω → ℝ) (h : Ω → Y) (k : Ω → Z) (g : Ω → ℝ) {B : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hgk : Reads k g) (hhk : Reads k h)
    (hg : ∀ z, |g z| ≤ B) (hB : 0 ≤ B) :
    |∑ z, p z * ((X z - pred p X h z) * g z)| ≤
      B * Real.sqrt (energy p X k - energy p X h) := by
  let D (z : Ω) := pred p X k z - pred p X h z
  have he : (∑ z, p z * ((X z - pred p X h z) * g z)) =
      ∑ z, p z * (D z * g z) := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    refine Eq.trans ?_ (orthogonal p X k g hp hgk)
    refine sum_congr rfl fun z _ => ?_
    unfold D
    ring
  rw [he]
  calc
    _ ≤ ∑ z, |p z * (D z * g z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, B * (p z * |D z|) := by
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul, abs_of_nonneg (hp z), abs_mul, ← mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hg z) (mul_nonneg (hp z) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      apply Real.le_sqrt_of_sq_le
      refine (Overlap.square_mean_le p (fun z => |D z|) hp hp1).trans_eq ?_
      simp only [sq_abs]
      exact step p X h k hp hhk

/-- A measure-preserving permutation fixing the score and coarse
observation can be applied to the test alone. -/
theorem swap_bound (p X : Ω → ℝ) (h : Ω → Y) (k : Ω → Z) (g : Ω → ℝ)
    (σ : Ω ≃ Ω) {B : ℝ} (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hpσ : ∀ z, p (σ z) = p z) (hxσ : ∀ z, X (σ z) = X z)
    (hhσ : ∀ z, h (σ z) = h z) (hgk : Reads k (g ∘ σ)) (hhk : Reads k h)
    (hg : ∀ z, |g z| ≤ B) (hB : 0 ≤ B) :
    |∑ z, p z * ((X z - pred p X h z) * g z)| ≤
      B * Real.sqrt (energy p X k - energy p X h) := by
  rw [← Equiv.sum_comp σ (fun z => p z * ((X z - pred p X h z) * g z))]
  have hm (z : Ω) := reads_pred p X h _ _ (hhσ z)
  simp only [hpσ,hxσ,hm]
  exact refined_bound p X h k (g ∘ σ) hp hp1 hgk hhk (fun z => hg (σ z)) hB

/-- The error of the product test is at most the sum of its individual
correlation bounds. All subproducts needed in the induction have the
same ambient index set. -/
theorem product_bound (p : Ω → ℝ) (u : I → Ω → ℝ) (S : Finset I) {c E : ℝ}
    (hp1 : ∑ z, p z = 1) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (h : ∀ i ∈ S, ∀ T ⊆ S, i ∉ T →
      |∑ z, p z * (u i z * ∏ j ∈ T, (1 + c * u j z))| ≤ E) :
    (∑ z, p z * ∏ i ∈ S, (1 + c * u i z)) ≤ 1 + S.card * E := by
  classical
  suffices ∀ T ⊆ S, (∑ z, p z * ∏ i ∈ T, (1 + c * u i z)) ≤ 1 + T.card * E from
    this S (Subset.refl S)
  intro T
  induction T using Finset.induction_on with
  | empty => simp [hp1]
  | @insert i T hi ih =>
    intro hT
    have hsub := (subset_insert i T).trans hT
    have herr := h i (hT (mem_insert_self i T)) T hsub hi
    let F (z : Ω) := ∏ j ∈ T, (1 + c * u j z)
    have hcorr : c * (∑ z, p z * (u i z * F z)) ≤ E := by
      have hE := (abs_nonneg _).trans herr
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans herr) hc.le).trans
        (mul_le_of_le_one_left hE (by linarith))
    calc
      _ = (∑ z, p z * F z) + c * (∑ z, p z * (u i z * F z)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        rw [prod_insert hi]
        unfold F
        ring
      _ ≤ (1 + T.card * E) + E := add_le_add (ih hsub) hcorr
      _ = _ := by rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring

end UniversalClique.FiniteScore
