module

public import UniversalClique.NativeScores

/-!
# A uniform public tag on a finite observation

An independent tag chooses the observation map. Including it in the
view lets us compute the predictor on each slice and average the
divergences of the slices with the same uniform weights.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {E Ω Y : Type} [Fintype E]

def tagged (q : Ω → ℝ) (w : E × Ω) : ℝ := (Fintype.card E : ℝ)⁻¹ * q w.2

def tagView (h : E → Ω → Y) (w : E × Ω) : E × Y := (w.1,h w.1 w.2)

variable [Fintype Ω]

private theorem slice (q : E × Ω → ℝ) (h : E → Ω → Y) (e : E) (y : Y) :
    marginal q (tagView h) (e,y) = marginal (fun z => q (e,z)) (h e) y := by
  rw [marginal, Fintype.sum_prod_type, sum_eq_single e]
  · simp [marginal, tagView]
  · intro i _ hi
    simp [tagView, hi]
  · simp

theorem tagged_marginal (q : Ω → ℝ) (h : E → Ω → Y) (e : E) (y : Y) :
    marginal (tagged q) (tagView h) (e,y) = (Fintype.card E : ℝ)⁻¹ * marginal q (h e) y := by
  rw [slice]
  simp only [marginal, tagged, mul_sum, mul_ite, mul_zero]

variable [Nonempty E]

theorem tagged_sum (q : Ω → ℝ) (hq : ∑ z, q z = 1) :
    ∑ z : E × Ω, tagged q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [tagged]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hq, mul_one, mul_inv_cancel₀ (by positivity)]

theorem tagged_pred (q : Ω → ℝ) (g : E × Ω → ℝ) (h : E → Ω → Y) (w : E × Ω) :
    pred (tagged q) g (tagView h) w = pred q (fun z => g (w.1,z)) (h w.1) w.2 := by
  rcases w with ⟨e,z⟩
  have hw : (fun t : E × Ω => tagged q t * g t) =
      (fun t => (Fintype.card E : ℝ)⁻¹ * (q t.2 * g t)) := by
    funext t
    rw [tagged, mul_assoc]
  unfold pred Pool.mean
  rw [hw, show tagView h (e,z) = (e,h e z) from rfl, slice, tagged_marginal]
  have hm := tagged_marginal (fun x => q x * g (e,x)) h e (h e z)
  simp only [slice, tagged] at hm
  rw [hm, mul_div_mul_left _ _ (by positivity)]

theorem tagged_kl [Fintype Y] (q p : Ω → ℝ) (h : E → Ω → Y) (C : ℝ)
    (hC : ∀ e, kl (marginal q (h e)) (marginal p (h e)) ≤ C) :
    kl (marginal (tagged q) (tagView h)) (marginal (tagged p) (tagView h)) ≤ C := by
  let k := (Fintype.card E : ℝ)⁻¹
  have hk : 0 < k := by unfold k; positivity
  rw [kl, Fintype.sum_prod_type]
  calc
    _ = ∑ e : E, k * kl (marginal q (h e)) (marginal p (h e)) := by
      refine sum_congr rfl fun e _ => ?_
      rw [kl, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [tagged_marginal, tagged_marginal, mul_div_mul_left _ _ hk.ne', mul_assoc]
    _ ≤ ∑ _e : E, k * C := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hC e) hk.le
    _ = C := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      unfold k
      rw [mul_inv_cancel₀ (by positivity), one_mul]

end UniversalClique.FiniteScore
