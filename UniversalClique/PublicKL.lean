module

public import UniversalClique.ClippingLoss
public import Mathlib.Data.Fintype.BigOperators

/-!
# Fixing common public information

A common public marginal factors out of both likelihoods. Combining the
conditional information, loss and discrepancy with separate positive
scales then selects one public value at which all three estimates hold.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {W A : Type} [Fintype W] [Fintype A]

/-- Factor the common public mass out of the finite log sum. A null
public atom contributes zero regardless of its conditional versions. -/
theorem public_kl (r : W → ℝ) (q p : W → A → ℝ) :
    kl (fun z : W × A => r z.1 * q z.1 z.2) (fun z => r z.1 * p z.1 z.2) =
      ∑ w, r w * kl (q w) (p w) := by
  rw [kl, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  by_cases h : r w = 0
  · simp [h]
  simp only [kl, mul_div_mul_left _ _ h, mul_sum, mul_assoc]

/-- The three normalized penalties have total expectation at most
three quarters, so a point in the support has total penalty below one. -/
theorem choose_public (r cost loss dist : W → ℝ) (C ε η : ℝ)
    (hc : 0 < C) (he : 0 < ε) (ht : 0 < η)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∑ w, r w = 1)
    (hc0 : ∀ w, 0 ≤ cost w) (he0 : ∀ w, 0 ≤ loss w) (ht0 : ∀ w, 0 ≤ dist w)
    (hcost : ∑ w, r w * cost w ≤ C) (hloss : ∑ w, r w * loss w ≤ ε/4)
    (hdist : ∑ w, r w * dist w ≤ η/4) :
    ∃ w, 0 < r w ∧ cost w ≤ 4*C ∧ loss w ≤ ε ∧ dist w ≤ η := by
  let f := fun w => cost w / (4*C) + loss w / ε + dist w / η
  have h4 : 0 < 4 * C := mul_pos (by norm_num) hc
  have h₁ : (∑ w, r w * cost w) / (4*C) ≤ 1/4 := by
    rw [div_le_iff₀ h4]
    linarith only [hcost]
  have h₂ : (∑ w, r w * loss w) / ε ≤ 1/4 := by
    rw [div_le_iff₀ he]
    linarith only [hloss]
  have h₃ : (∑ w, r w * dist w) / η ≤ 1/4 := by
    rw [div_le_iff₀ ht]
    linarith only [hdist]
  have hb : (∑ w, r w * f w) < 1 := by
    simp only [f, mul_add, sum_add_distrib, ← mul_div_assoc]
    simp only [div_eq_mul_inv, ← sum_mul] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  have hx : ∃ w, 0 < r w ∧ f w < 1 := by
    by_contra! h
    apply hb.not_ge
    rw [← hr1]
    refine sum_le_sum fun w _ => ?_
    rcases (hr w).eq_or_lt with hw|hw
    · simp [← hw]
    exact le_mul_of_one_le_right hw.le (h w hw)
  obtain ⟨w,hw,hf⟩ := hx
  have a := div_nonneg (hc0 w) h4.le
  have b := div_nonneg (he0 w) he.le
  have c := div_nonneg (ht0 w) ht.le
  unfold f at hf
  refine ⟨w,hw,?_,?_,?_⟩
  · exact (div_le_one h4).mp (by linarith only [hf,b,c])
  · exact (div_le_one he).mp (by linarith only [hf,a,c])
  · exact (div_le_one ht).mp (by linarith only [hf,a,b])

end UniversalClique.FiniteScore
