module

public import UniversalClique.RelativeEntropy
public import Mathlib.Tactic.Linarith

/-!
# Mass retained by a clipped likelihood ratio

Pointwise domination, then the quantitative loss bound of Section 1,
Step 3. All relative entropies and logarithms use nats.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

/-- The clipped change is bounded by the true mass, also on null atoms. -/
theorem retained_le {q p K : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    p * min K (q / p) ≤ q := by
  rcases hp.eq_or_lt with h | h
  · simpa [← h] using hq
  exact (mul_le_mul_of_nonneg_left (min_le_right K (q / p)) hp).trans_eq
    (mul_div_cancel₀ q h.ne')

/-- An elementary lower bound for each KL term. -/
theorem atom_log_lower {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hdom : 0 < q → 0 < p) :
    q - p ≤ q * Real.log (q / p) := by
  rcases hq.eq_or_lt with h | h
  · simp [← h, hp]
  have hp' := hdom h
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp' h)) hq
  rw [Real.log_div hp'.ne' h.ne', mul_sub q (p/q), mul_div_cancel₀ _ h.ne'] at h₁
  rw [Real.log_div h.ne' hp'.ne']
  linarith only [h₁]

theorem atom_clipping_loss {q p K : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hdom : 0 < q → 0 < p) (hK : 1 < K) :
    (q - p * min K (q/p)) * Real.log K ≤ q * Real.log (q/p) + p := by
  have hK₀ := zero_lt_one.trans hK
  rcases le_total K (q/p) with h | h
  · rw [min_eq_left h]
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log hK₀ h) hq
    have h₂ := mul_nonneg (mul_nonneg hp hK₀.le) (Real.log_pos hK).le
    linarith only [h₁, h₂, hp]
  · rw [min_eq_right h]
    have hm : p * (q/p) = q := by
      rcases hq.eq_or_lt with h₀ | h₀
      · simp [← h₀]
      · exact mul_div_cancel₀ _ (hdom h₀).ne'
    rw [hm, sub_self, zero_mul]
    linarith only [hq, atom_log_lower hq hp hdom]

variable {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ}

/-- For normalized masses the KL sum is nonnegative. -/
theorem kl_nonneg (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) :
    0 ≤ kl q p := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => atom_log_lower (hq x) (hp x) (hdom x))
  rw [Finset.sum_sub_distrib, hq1, hp1, sub_self] at h
  exact h

/-- Truncating the likelihood at K costs at most (KL + 1) / log K mass. -/
theorem clipping_loss (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    {K : ℝ} (hK : 1 < K) :
    1 - ∑ x, p x * min K (q x / p x) ≤ (kl q p + 1) / Real.log K := by
  rw [le_div_iff₀ (Real.log_pos hK)]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => atom_clipping_loss (hq x) (hp x) (hdom x) hK)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hq1, hp1] at h
  exact h

end UniversalClique.RelativeEntropy
