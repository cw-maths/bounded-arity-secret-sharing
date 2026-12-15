module

public import UniversalClique.Scheme
public import Mathlib.Tactic.Linarith

/-!
# Recognizing records with a supported representative in the core

Keep a record if some atom of positive mass in the finite core produces
it. The decision uses the record alone. All rejected outcomes together
have mass at most the error allowed for the core.
-/

@[expose] public section

namespace UniversalClique.Compression

open scoped ENNReal

theorem good_event {Ω R : Type} (μ : PMF Ω) (F : Finset Ω) (r : Ω → R) (ε : ℝ)
    (hF : (∑ w ∈ F, (μ w).toReal) ≥ 1 - ε) :
    ∃ good : R → Bool, ((μ.map r).map good false).toReal ≤ ε ∧
      ∀ z, good z = true → ∃ w ∈ F, w ∈ μ.support ∧ r w = z := by
  classical
  let good (z : R) := decide (∃ w ∈ F, w ∈ μ.support ∧ r w = z)
  refine ⟨good, ?_, fun _ h => of_decide_eq_true h⟩
  let q := (μ.map r).map good
  have hc : (∑ w ∈ F, μ w) ≤ q true := by
    unfold q
    rw [PMF.map_comp, PMF.map_apply]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (sum_le_tsum F)
    by_cases h : w ∈ μ.support
    · have he : good (r w) = true := decide_eq_true ⟨w,hw,h,rfl⟩
      simp only [Function.comp_apply, he, ite_true, le_refl]
    · rw [(μ.apply_eq_zero_iff w).mpr h]
      exact bot_le
  have hm := ENNReal.toReal_mono (q.apply_ne_top true) hc
  rw [ENNReal.toReal_sum (fun w _ => μ.apply_ne_top w)] at hm
  have hs := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at hs
  have hsum := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _), ENNReal.toReal_one] at hsum
  change (q false).toReal ≤ ε
  linarith only [hm, hsum, hF]

end UniversalClique.Compression
