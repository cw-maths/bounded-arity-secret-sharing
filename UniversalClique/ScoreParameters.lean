module

public import UniversalClique.FinitePrediction

/-!
# A uniform clipping threshold and prediction tolerance

Split the desired absolute error equally between the likelihood tail
and the rescaled prediction residual. The choices depend only on the
information bound and the desired error.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

theorem choose_threshold (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K δ : ℝ, 1 < K ∧ 0 < δ ∧ (M + 1) / Real.log K + K * Real.sqrt δ ≤ ε := by
  let K := Real.exp (2 * (M + 1) / ε)
  have hK : 1 < K := Real.one_lt_exp_iff.mpr (by positivity)
  have hk := zero_lt_one.trans hK
  have hx : 0 < ε / (2 * K) := by positivity
  refine ⟨K, (ε / (2 * K)) ^ 2, hK, sq_pos_of_pos hx, ?_⟩
  have hlog : Real.log K = 2 * (M + 1) / ε := Real.log_exp _
  rw [hlog, Real.sqrt_sq hx.le]
  have hm : 0 < M + 1 := by positivity
  apply le_of_eq
  field_simp
  ring

end UniversalClique.FiniteScore
