module

public import UniversalClique.LabelProjection
public import UniversalClique.Parameters

/-!
# Averaged single-history error

The index t can contain the history length, the history itself and the
ordered pair. Each law here is conditional on that index. All budgets
are needed only after integration over t.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

open Merge

variable {T Ω W V A X : Type} [Fintype T]

private theorem mean_sqrt (w f : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hf : ∀ t, 0 ≤ f t) :
    ∑ t, w t * Real.sqrt (f t) ≤ Real.sqrt (∑ t, w t * f t) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [Real.sq_sqrt (hf _)] using
    Overlap.square_mean_le w (fun t => Real.sqrt (f t)) hw hw1

/-- Average equation (4) under the bounds in (3). The separate directed
arm budgets suffice. -/
theorem mean_test (w Y err P U V' : T → ℝ)
    (C K ε : ℝ) (R N : ℕ) (hK : 0 ≤ K)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hP : ∀ t, 0 ≤ P t) (hU : ∀ t, 0 ≤ U t) (hV : ∀ t, 0 ≤ V' t)
    (hlocal : ∀ t, Y t ≤ err t + Real.sqrt (P t / 2) +
      K * (Real.sqrt (2 * U t) + Real.sqrt (2 * V' t)))
    (herr : ∑ t, w t * err t ≤ ε)
    (hp : ∑ t, w t * P t ≤ 8 * C / R + 8 * C / ((N : ℝ) - R))
    (hu : ∑ t, w t * U t ≤ 4 * C / ((N : ℝ) - R))
    (hv : ∑ t, w t * V' t ≤ 4 * C / ((N : ℝ) - R)) :
    ∑ t, w t * Y t ≤ testError C K ε R N := by
  have pa := mean_sqrt w (fun t => P t / 2) hw hw1 (fun t => div_nonneg (hP t) (by norm_num))
  have ha : (∑ t, w t * Real.sqrt (P t / 2)) ≤
      Real.sqrt (4 * C / R + 4 * C / ((N : ℝ) - R)) := by
    refine pa.trans (Real.sqrt_le_sqrt ?_)
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] at hp ⊢
    linarith only [hp]
  have arm (u : T → ℝ) (h : ∀ t, 0 ≤ u t)
      (hcost : ∑ t, w t * u t ≤ 4 * C / ((N : ℝ) - R)) :
      ∑ t, w t * Real.sqrt (2 * u t) ≤ Real.sqrt (8 * C / ((N : ℝ) - R)) := by
    refine (mean_sqrt w (fun t => 2 * u t) hw hw1
      (fun t => mul_nonneg (by norm_num) (h t))).trans (Real.sqrt_le_sqrt ?_)
    simp only [mul_left_comm (w _) 2, ← Finset.mul_sum]
    simp only [div_eq_mul_inv] at hcost ⊢
    linarith only [hcost]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun t _ => mul_le_mul_of_nonneg_left (hlocal t) (hw t)
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (w _) K, ← Finset.mul_sum] at hsum
  unfold testError
  linarith only [hsum, herr, ha, mul_le_mul_of_nonneg_left (arm U hU hu) hK,
    mul_le_mul_of_nonneg_left (arm V' hV hv) hK]

variable [Fintype Ω] [Fintype W] [Fintype V] [Fintype A] [Fintype X]

/-- Convert the averaged conditional KL bounds to the weighted failure
bound required by the discarded-history comparison. -/
theorem projected_mean_test (w : T → ℝ) (q p : T → Ω → ℝ)
    (i j : T → Endpoint Ω W V A) (u v : T → W → X) (B : T → Finset Ω)
    (C K ε : ℝ) (R N : ℕ) (hK : 0 ≤ K)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hq : ∀ t z, 0 ≤ q t z) (hp : ∀ t z, 0 ≤ p t z)
    (hdom : ∀ t z, 0 < q t z → 0 < p t z) (hq1 : ∀ t, ∑ z, q t z = 1)
    (hind : ∀ t, IndependentVertices (i t) (j t) (p t))
    (hfill : ∀ t, SeparateFillings (i t) (j t) (p t))
    (hl : ∀ t, Screens (p t) (B t) (i t).observe (j t).observe (u t))
    (hr : ∀ t, Screens (p t) (B t) (j t).observe (i t).observe (v t))
    (herr : ∑ t, w t * ∑ z ∈ B t, q t z ≤ ε)
    (hpair : ∑ t, w t * kl (q t) (comparison (i t) (j t) (q t) (p t)) ≤
      8 * C / R + 8 * C / ((N : ℝ) - R))
    (hu : ∑ t, w t * (i t).armCost (q t) (p t) ≤ 4 * C / ((N : ℝ) - R))
    (hv : ∑ t, w t * (j t).armCost (q t) (p t) ≤ 4 * C / ((N : ℝ) - R)) :
    ∑ t, w t * ∑ z ∈ B t, p t z *
      ((i t).projected (q t) (p t) (u t) K (u t ((i t).observe z)) *
       (j t).projected (q t) (p t) (v t) K (v t ((j t).observe z))) ≤ testError C K ε R N := by
  have hn (t : T) (e f : Endpoint Ω W V A) (hf : SeparateFillings e f (p t)) :
      0 ≤ e.armCost (q t) (p t) := by
    rw [← e.single_kl (hq t) (hp t) (hdom t)]
    refine kl_nonneg (marginal_nonneg (hq t) _) ?_ (e.single_pos (hq t) (hp t) (hdom t))
      ?_ (e.single_sum (hq t) (hp t) (hdom t) (hq1 t) hf)
    · exact fun x => mul_nonneg (marginal_nonneg (hp t) _ _) (e.update_nonneg (hq t) (hp t) _)
    · simpa only [mul_one, hq1] using marginal_sum (q t) e.observe (fun _ => 1)
  refine mean_test w _ _ _ _ _ C K ε R N hK hw hw1 ?_
    (fun t => hn t _ _ (hfill t)) (fun t => hn t _ _ (hfill t).symm) ?_ herr hpair hu hv
  · exact fun t => kl_nonneg (hq t) (comparison_nonneg _ _ (hq t) (hp t))
      (comparison_pos _ _ (hq t) (hp t) (hdom t)) (hq1 t)
      (comparison_sum _ _ (hq t) (hp t) (hdom t) (hq1 t) (hind t) (hfill t))
  · exact fun t => clipping_bound_projected (hq t) (hp t) (hdom t) (hq1 t)
      (hind t) (hfill t) (B t) (hl t) (hr t) hK

end UniversalClique.RelativeEntropy
