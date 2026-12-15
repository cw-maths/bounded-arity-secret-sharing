module

public import UniversalClique.SplitLaw

/-!
# Marginals of the conditionally independent triple

Summing either factor of the conditional product recovers the mass
of the shared coordinate. A zero denominator forces both joint
marginals on that fibre to vanish.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy
open scoped Classical

private theorem last_sum {Ω X Z : Type} [Fintype Ω] [Fintype X] [Fintype Z]
    (q : Ω → ℝ) (f : Ω → X × Z) (z : Z) :
    (∑ x, marginal q f (x,z)) = marginal q (fun w => (f w).2) z := by
  have h := marginal_sum q f (fun t => if t.2 = z then 1 else 0)
  rw [Fintype.sum_prod_type] at h
  simpa only [marginal, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

private theorem cancel_last {Ω X Z : Type} [Fintype Ω] [Fintype X] [Fintype Z]
    (q : Ω → ℝ) (hq : ∀ a, 0 ≤ q a) (f : Ω → X × Z) (x : X) (z : Z) :
    let a := marginal q f (x,z)
    let b := marginal q (fun w => (f w).2) z
    a * b / b = a := by
  intro a b
  by_cases h : b = 0
  · have hs : (∑ y, marginal q f (y,z)) = 0 := (last_sum q f z).trans h
    have ha : a = 0 := (sum_eq_zero_iff_of_nonneg
      (fun y _ => marginal_nonneg hq f (y,z))).mp hs x (mem_univ x)
    simp [ha]
  exact mul_div_cancel_right₀ _ h

private theorem ext_sum {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (h : ∀ g : Ω → ℝ, (∑ z, p z * g z) = ∑ z, q z * g z) : p = q := by
  funext x
  simpa [mul_ite] using h (fun z => if z = x then 1 else 0)

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (q : X × Y × Z → ℝ) (hq : ∀ z, 0 ≤ q z)

include hq

theorem split_nn (z : X × Y × Z) : 0 ≤ splitLaw q z :=
  div_nonneg (mul_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hq _ _)) (marginal_nonneg hq _ _)

theorem split_dom (z : X × Y × Z) (hz : 0 < q z) : 0 < splitLaw q z :=
  div_pos (mul_pos (marginal_pos hq hz (fun z => (z.1,z.2.2))) (marginal_pos hq hz Prod.snd))
    (marginal_pos hq hz (fun z => z.2.2))

theorem split_first :
    marginal (splitLaw q) (fun z => (z.1,z.2.2)) = marginal q (fun z => (z.1,z.2.2)) := by
  apply ext_sum
  intro g
  rw [marginal_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [← sum_mul]
  apply congrArg (· * g (x,z))
  simp only [splitLaw, ← sum_div, ← mul_sum, last_sum q Prod.snd]
  exact cancel_last q hq (fun t => (t.1,t.2.2)) x z

theorem split_second :
    marginal (splitLaw q) Prod.snd = marginal q Prod.snd := by
  apply ext_sum
  intro g
  rw [marginal_sum, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun yz _ => ?_
  simp only [← sum_mul]
  apply congrArg (· * g yz)
  simp only [splitLaw, ← sum_div, ← sum_mul, last_sum q (fun t => (t.1,t.2.2))]
  rw [mul_comm]
  exact cancel_last q hq Prod.snd yz.1 yz.2

theorem split_sum (hq1 : ∑ z, q z = 1) : ∑ z, splitLaw q z = 1 := by
  have h := marginal_sum (splitLaw q) Prod.snd (fun _ => 1)
  rw [split_second q hq, marginal_sum] at h
  simpa only [mul_one, hq1] using h.symm

end UniversalClique.FiniteScore
