module

public import UniversalClique.BranchMarginals

/-!
# Decoding after compression

If a decoder is correct on a common good event, its probability of
failure in either fair-bit branch is at most twice the probability
outside that event.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

theorem branch_error {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
    (μ : PMF Ω) (x : Ω → X) (s : Ω → Bool) (y : Ω → Y) (z : Ω → Z)
    (good : Ω → Bool) (ε : ℝ) (hgood : (μ.map good false).toReal ≤ ε)
    (d : X × Y × Z → Bool) (hd : ∀ w, good w = true → d (x w,y w,z w) = s w) (b : Bool) :
    marginal (branch (weights (μ.map (full x s y z))) b) d (!b) ≤ 2 * ε := by
  rw [branch_mass]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hgood) (by norm_num)
  change _ ≤ weights (μ.map good) false
  rw [← weights_map, ← weights_map]
  apply sum_le_sum
  intro w _
  by_cases h : good w = true
  · cases b <;> simp [h, hd w h]
  · have hg : good w = false := by simpa using h
    simp only [hg, ite_true]
    split
    · exact le_rfl
    · exact weights_nn μ w

end UniversalClique.FiniteScore
