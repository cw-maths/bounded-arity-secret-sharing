module

public import UniversalClique.ArrayLaw

/-!
# Conditional expectation at one specified history

The integral identity holds even at a history with zero mass under
the convention used by `given`.
-/

@[expose] public section

namespace UniversalClique.HistoryChain

open RelativeEntropy Finset

theorem given_test {Ω H X : Type*} [Fintype Ω] [Fintype X] [DecidableEq H]
    (q : Ω → ℝ) (h : Ω → H) (x : Ω → X) (a : H) (f : X → ℝ) :
    (∑ z, given q h x a z * f z) =
      (∑ ω, q ω * (if h ω = a then f (x ω) else 0)) / marginal q h a := by
  simp only [given, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply congrArg (· * (marginal q h a)⁻¹)
  unfold marginal
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (x ω)]
  · by_cases e : h ω = a <;> simp [e]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

end UniversalClique.HistoryChain
