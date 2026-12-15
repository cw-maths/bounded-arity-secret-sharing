module

public import UniversalClique.FiniteArray

/-!
# Stability of singleton privacy and average decoder error

Changing each branch by at most δ in total variation changes the
average singleton discrepancy by at most 2δ. The same tolerance
suffices for the ordinary error of either branch, even for measures
with unequal total mass.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open Finset MergeUpper RelativeEntropy HistoryChain.Records

private theorem tv_change {X : Type} [Fintype X] (a b c d : X → ℝ) :
    tv a b ≤ tv c d + (tv a c + tv b d) := by
  have hs : ∑ x, |a x - b x| ≤ ∑ x, (|c x - d x| + (|a x - c x| + |b x - d x|)) := by
    refine sum_le_sum fun x _ => ?_
    rw [show a x - b x = (c x - d x) + ((a x - c x) + -(b x - d x)) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa only [abs_neg] using abs_add_le (a x - c x) (-(b x - d x))
  simp only [sum_add_distrib] at hs
  unfold tv
  linarith only [hs]

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (d : Decoder m V A L) (μ ν : Bool → Outcome m V A L → ℝ) {δ : ℝ}
    (h : ∀ s, tv (ν s) (μ s) ≤ δ) (hδ : 0 ≤ δ)

include h hδ

/-- Both projections onto one site's observation contract the
corresponding branch discrepancy. -/
theorem privacy_le : (tests d).privacy ν ≤ (tests d).privacy μ + 2 * δ := by
  let f := fun (q : Bool → Outcome m V A L → ℝ) i => tv (marginal (q false) ((tests d).view i))
    (marginal (q true) ((tests d).view i))
  have hi (i : Fin m) : f ν i ≤ f μ i + (δ + δ) := by
    refine (tv_change _ _ _ _).trans (add_le_add le_rfl (add_le_add ?_ ?_))
    · exact (tv_marginal _ _ _).trans (h false)
    · exact (tv_marginal _ _ _).trans (h true)
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change (∑ i, f ν i) / (m : ℝ) ≤ (∑ i, f μ i) / (m : ℝ) + 2 * δ
  by_cases hm : m = 0
  · simp [hm, hδ]
  have hm' : 0 < (m : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right hs hm'.le).trans_eq ?_
  rw [add_div, mul_div_cancel_left₀ _ hm'.ne', two_mul]

/-- Changing the law affects each error event by at most its full
ℓ¹ discrepancy. The diagonal is excluded from the ordered-pair mean. -/
theorem error_le (s : Bool) :
    (tests d).error (ν s) s ≤ (tests d).error (μ s) s + 2 * δ := by
  have hi (i k : Fin m) : (tests d).loss (ν s) s i k ≤ (tests d).loss (μ s) s i k + 2 * δ := by
    rw [← sub_le_iff_le_add']
    unfold Tests.loss
    rw [← sum_sub_distrib]
    have ht := h s
    unfold tv at ht
    refine le_trans ?_ (show (∑ z, |ν s z - μ s z|) ≤ 2 * δ by linarith only [ht])
    apply sum_le_sum
    intro z _
    by_cases e : (tests d).answer i k z ≠ s
    · simp only [ite_eq_left e, mul_one]
      exact le_abs_self _
    · simp [e]
  let t := fun q (i k : Fin m) => if i = k then (0 : ℝ) else (tests d).loss q s i k
  have hk (i k : Fin m) : t (ν s) i k ≤ t (μ s) i k + (2 * δ - if i = k then 2 * δ else 0) := by
    by_cases e : i = k
    · simp [t, e]
    simpa only [t, ite_eq_right e, sub_zero] using hi i k
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => hk i k
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, sum_ite_eq, mem_univ,
    ite_true, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  let n := (m : ℝ) * (m - 1 : ℝ)
  change (∑ i, ∑ k, t (ν s) i k) / n ≤ (∑ i, ∑ k, t (μ s) i k) / n + 2 * δ
  by_cases hm : m ≤ 1
  · have hz : n = 0 := by
      rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
      · simp [n, h0]
      · simp [n, h1]
    simp [hz, hδ]
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hn : 0 < n := mul_pos (by positivity) (sub_pos.mpr hm')
  refine (div_le_div_of_nonneg_right hs hn.le).trans_eq ?_
  rw [add_div]
  congr 1
  rw [div_eq_iff hn.ne']
  unfold n
  ring

end UniversalClique.ArrayModel
