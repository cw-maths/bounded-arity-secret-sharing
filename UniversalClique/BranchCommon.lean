module

public import UniversalClique.BitBranch

/-!
# A common observation of both branches

The law after forgetting the bit averages the two branch laws. Hence
any observation with the same marginal in both branches also has that
marginal under the original law after forgetting the bit.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

theorem common_projection {X Y Z V : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (q : X × (Bool × Y) × Z → ℝ) (f : X × Y × Z → V)
    (h : marginal (branch q false) f = marginal (branch q true) f) (b : Bool) :
    marginal (branch q b) f = marginal (marginal q dropBit) f := by
  funext v
  let g := fun w => if f w = v then (1 : ℝ) else 0
  have test (p : X × Y × Z → ℝ) : marginal p f v = ∑ w, p w * g w := by
    simp only [g, marginal, mul_ite, mul_one, mul_zero]
  have ht : marginal (branch q false) f v + marginal (branch q true) f v =
      2 * marginal (marginal q dropBit) f v := by
    rw [test, test, test, marginal_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, dropBit, branch, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    ring
  rw [h] at ht
  cases b
  · rw [h]
    linarith only [ht]
  · linarith only [ht]

end UniversalClique.FiniteScore
