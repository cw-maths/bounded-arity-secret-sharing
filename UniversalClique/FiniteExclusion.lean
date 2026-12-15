module

public import UniversalClique.Parameters
public import UniversalClique.Projection

/-!
# Uniform exclusion of finite merged experiments

This is the endpoint of the estimates in Section 1, Step 4. It concerns
the merged experiments defined below. The construction of these experiments
from the independent vertices and edge kernels of Lemma 1 is still needed.
-/

@[expose] public section

namespace UniversalClique.Merge

open MergeUpper

/-- A merged experiment with the budgets predicted by (3), (4), and the
two-column estimate. N is the number of sites before partitioning. The
type I labels the tested pool. The two raw alphabets D and E include
the labels to their respective histories. -/
def Feasible (C K ε : ℝ) (R N : ℕ) : Prop :=
  ∃ (J A B I X V L Z D E : Type)
    (_ : Fintype J) (_ : Fintype A) (_ : Fintype B) (_ : Fintype I) (_ : DecidableEq I)
    (_ : Fintype X) (_ : Fintype V) (_ : Fintype L) (_ : Fintype Z) (_ : Fintype D) (_ : Fintype E)
    (m : Experiment J A B I X V L Z) (r : Raw J A I X D) (s : Raw J B I X E)
    (d : Trial J A B I Z → Bool),
    let n := (Fintype.card I : ℝ)
    (N : ℝ) / 4 ≤ n ∧
    m.Valid K ∧ r.Valid m.first m.base K ∧ s.Valid m.second m.base K ∧
    (∑ j, m.w j * ∑ i, tv (r.full m.first j i) (s.full m.second j i)) ≤ n * (1 / 4) ∧
    r.cost m.first m.w ≤ n * (4*C) ∧ s.cost m.second m.w ≤ n * (4*C) ∧
    HasComparison m.law d false m.f₀ K (testError C K ε R N) (columnCost C R N) ∧
    HasComparison m.law d true m.f₁ K (testError C K ε R N) (columnCost C R N)

/-- An information budget determines the clipping level and a strictly
positive error tolerance. The same size threshold works for every choice
of cutoff in the range and all finite alphabets. -/
theorem eventual_exclusion (C : ℝ) (hC : 0 ≤ C) :
    ∃ K ε : ℝ, 1 < K ∧ 0 < ε ∧ ∃ R₀ : ℕ, 0 < R₀ ∧ ∃ M : ℕ, ∀ N ≥ M,
      4 * R₀ ≤ N ∧ ∀ R, R₀ ≤ R → R < 2 * R₀ → ¬ Feasible C K ε R N := by
  obtain ⟨K, ε, hK, hlog, hε, R₀, hr, M, hM⟩ := parameters C hC
  refine ⟨K, ε, hK, hε, R₀, hr, M, fun N hN => ?_⟩
  obtain ⟨hsize, hpool, hall⟩ := hM N hN
  refine ⟨hsize, fun R ha hb => ?_⟩
  rintro ⟨J, A, B, I, X, V, L, Z, D, E, _, _, _, _, _, _, _, _, _, _, _,
    m, r, s, d, hn, v, h₀, h₁, htv, hc₀, hc₁, c₀, c₁⟩
  have hcost : 0 ≤ columnCost C R N := by
    have hrn : (R : ℝ) ≤ N := by exact_mod_cast (show R ≤ N by omega)
    exact div_nonneg (by positivity) (sub_nonneg.mpr hrn)
  have hpriv := Experiment.privacy_of_tv v h₀ h₁ htv
  have h := Experiment.finite_obstruction v hK (4*C) hlog h₀ h₁ hpriv hc₀ hc₁
    (hpool.trans hn) d c₀ c₁ hcost hcost
  exact h ⟨hall R ha hb, hall R ha hb⟩

end UniversalClique.Merge
