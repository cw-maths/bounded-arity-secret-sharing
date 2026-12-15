module

public import UniversalClique.KLPacking
public import Mathlib.Tactic.FieldSimp

/-!
# Finite product tests with a bounded reference mean

A single joint moment bound of two allows approximation of each factor.
Dividing the test by two costs at most one nat in the KL estimate.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

private theorem log_factor {c u : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hu : |u| ≤ 1) :
    0 < 1 + c*u ∧ c*u - 2*c^2 ≤ Real.log (1 + c*u) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have h1 : 1/2 ≤ 1 + c*u := by nlinarith
  have hp : 0 < 1 + c*u := by linarith
  refine ⟨hp, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)⟩
  have hs : (c*u)^2 ≤ c^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hh : (c*u)^2 ≤ 2*c^2*(1+c*u) :=
    hs.trans (by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h1)])
  field_simp
  nlinarith

/-- Each test has a lower bound on its mean after the change of law.
No independence assumption is required beyond the joint moment bound. -/
theorem test_bound {Ω I : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (S : Finset I) (u : I → Ω → ℝ)
    {c δ : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hd : ∀ z, 0 < q z → 0 < p z) (hn : ∑ z, q z = 1)
    (hu : ∀ i ∈ S, ∀ z, |u i z| ≤ 1)
    (hδ : ∀ i ∈ S, δ ≤ ∑ z, q z * u i z)
    (hprod : ∑ z, p z * (∏ i ∈ S, (1 + c*u i z)) ≤ 2) :
    (S.card : ℝ) * (c*δ - 2*c^2) ≤ kl q p + 1 := by
  let Y := fun z => ∏ i ∈ S, (1 + c*u i z)
  have hy (z) : 0 < Y z := prod_pos fun i hi => (log_factor hc hc' (hu i hi z)).1
  have hmean : ∑ z, p z * (Y z / 2) ≤ 1 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    change (∑ z, p z * Y z) * (2 : ℝ)⁻¹ ≤ 1
    change (∑ z, p z * Y z) ≤ 2 at hprod
    linarith only [hprod]
  have htest := log_test_le_kl (fun z => Y z / 2) hq hp hd hn
    (fun z => div_nonneg (hy z).le (by norm_num))
    (fun z _ => div_pos (hy z) (by norm_num)) hmean
  simp only [Real.log_div (hy _).ne' (by norm_num : (2 : ℝ) ≠ 0),
    mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul] at htest
  calc
    _ = ∑ _i ∈ S, (c*δ - 2*c^2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ z, q z * Real.log (1 + c*u i z) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ c * (∑ z, q z * u i z) - 2*c^2 :=
          sub_le_sub (mul_le_mul_of_nonneg_left (hδ i hi) hc.le) le_rfl
        _ = ∑ z, q z * (c*u i z - 2*c^2) := by
          simp only [mul_sub, mul_left_comm (q _) c, sum_sub_distrib, ← mul_sum, ← sum_mul, hn,
            one_mul]
        _ ≤ _ := sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (log_factor hc hc' (hu i hi z)).2 (hq z)
    _ = ∑ z, q z * Real.log (Y z) := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      unfold Y
      rw [Real.log_prod (fun i hi => (log_factor hc hc' (hu i hi z)).1.ne'), mul_sum]
    _ ≤ _ := by linarith only [htest, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end UniversalClique.FiniteScore
