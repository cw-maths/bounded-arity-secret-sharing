module

public import UniversalClique.KeyProduct

/-!
# Probabilities of partial key observations

The observation fixes the public tag and the selected keys. When
summing over its fibre, every unselected key contributes a factor of
one, including when the observation itself has mass zero.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {I W X : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype X]
  (r : W → ℝ) (p : W → I → X → ℝ) (hp : ∀ w i, ∑ x, p w i x = 1)

include hp

theorem product_observe (S : Finset I) (z : W × (I → X)) :
    marginal (product r p) (observe S) (observe S z) =
      r z.1 * ∏ i ∈ S, p z.1 i (z.2 i) := by
  let q (i : I) (x : X) := if i ∈ S then (if x = z.2 i then p z.1 i x else 0)
    else p z.1 i x
  have he (f : I → X) : (@ite ℝ (observe S (z.1,f) = observe S z) (Classical.propDecidable _)
      (product r p (z.1,f)) 0) = r z.1 * ∏ i, q i (f i) := by
    by_cases h : ∀ i ∈ S, f i = z.2 i
    · rw [ite_eq_left ((observe_eq S (z.1,f) z).mpr ⟨rfl,h⟩)]
      apply congrArg (r z.1 * ·)
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [q,hi,h i hi]
      · simp [q,hi]
    · push Not at h
      obtain ⟨i,hi,hne⟩ := h
      have hx : observe S (z.1,f) ≠ observe S z :=
        fun e => hne (((observe_eq _ _ _).mp e).2 i hi)
      rw [ite_eq_right hx, prod_eq_zero (mem_univ i) (by simp [q,hi,hne]), mul_zero]
  rw [marginal, Fintype.sum_prod_type, sum_eq_single z.1]
  · refine Eq.trans (sum_congr rfl fun f _ => he f) ?_
    simp only [← mul_sum, ← Fintype.prod_sum (κ := fun _ : I => X) q]
    apply congrArg (r z.1 * ·)
    rw [← prod_subset (subset_univ S) (f := fun i => ∑ x, q i x)
      (fun i _ hi => by simp [q,hi,hp])]
    exact prod_congr rfl fun i hi => by simp [q,hi]
  · intro w _ hw
    exact sum_eq_zero fun f _ => ite_eq_right
      (fun h => hw ((observe_eq S (w,f) z).mp h).1)
  · simp

theorem product_sum (hr : ∑ w, r w = 1) : ∑ z, product r p z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [product, ← mul_sum, ← Fintype.prod_sum (κ := fun _ : I => X) (p _),
    hp, prod_const_one, mul_one, hr]

end UniversalClique.FiniteScore
