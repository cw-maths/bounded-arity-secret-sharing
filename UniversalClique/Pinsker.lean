module

public import UniversalClique.RelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Pinsker's inequality for the finite KL sum

The scalar estimate is proved by differentiating the gap as a function
of the inverse density. Its derivative has the sign of a cube. A weighted
square argument then gives the exact constant for natural logarithms.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

open Set

/-- A lower bound for the difference between the logarithm and its
tangent at one, as a function of the inverse density. -/
theorem log_gap {t : ℝ} (ht : 0 < t) :
    3 * (t - 1)^2 / (2 * (1 + 2 * t)) ≤ t - 1 - Real.log t := by
  let F : ℝ → ℝ := fun x => x - 1 - Real.log x - 3 * (x - 1)^2 / (2 * (1 + 2*x))
  let D : ℝ → ℝ := fun x => (x - 1)^3 / (x * (1 + 2*x)^2)
  have hderiv : ∀ x, 0 < x → HasDerivAt F (D x) x := by
    intro x hx
    have h := hasDerivAt_id' x
    have h₁ := (h.sub_const 1).sub (h.log hx.ne')
    have h₂ := (((h.sub_const 1).pow 2).const_mul 3).div
      (((h.const_mul 2).const_add 1).const_mul 2) (by dsimp; positivity)
    convert h₁.sub h₂ using 1
    dsimp [D]
    field_simp
    ring
  have hmin : F 1 ≤ F t := by
    rcases le_total t 1 with h | h
    · have H : AntitoneOn F (Icc t 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t 1)
          (fun x hx => (hderiv x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv x (ht.trans_le (interior_subset hx).1)).hasDerivWithinAt) ?_
        intro x hx
        have hx₀ := ht.trans_le (interior_subset hx).1
        have hx₁ : x - 1 ≤ 0 := sub_nonpos.mpr (interior_subset hx).2
        exact div_nonpos_of_nonpos_of_nonneg
          (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx₁)
          (by positivity)
      exact H ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have H : MonotoneOn F (Icc 1 t) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
          (fun x hx => (hderiv x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx =>
            (hderiv x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt) ?_
        intro x hx
        have hx₀ : 0 < x := zero_lt_one.trans_le (interior_subset hx).1
        have hx₁ : 0 ≤ x - 1 := sub_nonneg.mpr (interior_subset hx).1
        exact div_nonneg (pow_nonneg hx₁ _) (by positivity)
      exact H ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simpa [F, sub_nonneg] using hmin

/-- Pointwise KL bound, including zero-mass atoms. -/
theorem atom_gap {q p : ℝ} (hq : 0 ≤ q) (_hp : 0 ≤ p) (hdom : 0 < q → 0 < p) :
    3 * |q - p|^2 ≤ 2 * (q + 2*p) * (q * Real.log (q / p) - q + p) := by
  rw [sq_abs]
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    nlinarith only [sq_nonneg p]
  have hp' := hdom h
  have h₁ := log_gap (div_pos hp' h)
  rw [Real.log_div hp'.ne' h.ne', div_le_iff₀ (by positivity)] at h₁
  rw [Real.log_div h.ne' hp'.ne']
  field_simp at h₁
  linarith only [h₁]

/-- The local square estimate used to sum the pointwise KL bounds. -/
theorem weighted_gap {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hdom : 0 < q → 0 < p)
    (u : ℝ) :
    6 * u * |q-p| ≤ 6 * (q * Real.log (q/p) - q + p) + (q + 2*p)*u^2 := by
  rcases (show 0 ≤ q + 2*p by positivity).eq_or_lt with h | h
  · have h₁ : q = 0 := by linarith
    have h₂ : p = 0 := by linarith
    simp [h₁, h₂]
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg (3*|q-p| - (q+2*p)*u), atom_gap hq hp hdom]

variable {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}

/-- Finite Pinsker, squared form, with the full L¹ distance. -/
theorem pinsker_sq (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) :
    (∑ x, |q x - p x|)^2 ≤ 2 * kl q p := by
  let u := ∑ x, |q x - p x|
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => weighted_gap (hq x) (hp x) (hdom x) u)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hp1] at h
  unfold kl
  dsimp [u] at h
  linarith only [h]

/-- Finite Pinsker in the form used for the site errors in (4). -/
theorem pinsker (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) :
    ∑ x, |q x - p x| ≤ Real.sqrt (2 * kl q p) :=
  Real.le_sqrt_of_sq_le (pinsker_sq hq hp hdom hq1 hp1)

/-- The tested event bound. The factor of two improvement over the
full L¹ bound uses that the two mass functions have equal total mass. -/
theorem pinsker_event (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    (B : Finset Ω) :
    ∑ x ∈ B, p x ≤ ∑ x ∈ B, q x + Real.sqrt (kl q p / 2) := by
  classical
  have h₁ : (∑ x, if x ∈ B then 2 * (p x - q x) else 0) ≤
      ∑ x, (|q x - p x| + (p x - q x)) := by
    apply Finset.sum_le_sum
    intro x _
    split
    · linarith only [neg_le_abs (q x - p x)]
    · linarith only [le_abs_self (q x - p x)]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hp1, hq1] at h₁
  have h₂ : Real.sqrt (2 * kl q p) = 2 * Real.sqrt (kl q p / 2) := by
    calc
      _ = Real.sqrt (2^2 * (kl q p / 2)) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h₃ := pinsker hq hp hdom hq1 hp1
  rw [h₂] at h₃
  linarith only [h₁, h₃]

end UniversalClique.RelativeEntropy
