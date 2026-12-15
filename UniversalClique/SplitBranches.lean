module

public import UniversalClique.BitBranch
public import UniversalClique.SplitLaw
public import UniversalClique.Comparison

/-!
# The same split reference for both secret branches

The bit is independent of the second and third observations together.
After making the first two observations independent given the third,
conditioning on either bit therefore yields one common reference law.
The two branch divergences sum to twice the full divergence.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

private theorem project_twice {Ω W T : Type} [Fintype Ω] [Fintype W]
    (p : Ω → ℝ) (f : Ω → W) (g : W → T) :
    marginal (marginal p f) g = marginal p (g ∘ f) :=
  funext (marginal_comp p f g)

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (q : X × (Bool × Y) × Z → ℝ)
  (h : ∀ y z, marginal q Prod.snd ((false,y),z) = marginal q Prod.snd ((true,y),z))

private theorem forget_bit (y : Y) (z : Z) :
    marginal (marginal q dropBit) Prod.snd (y,z) =
      marginal q Prod.snd ((true,y),z) + marginal q Prod.snd ((false,y),z) := by
  let f := fun t : (Bool × Y) × Z => (t.1.2,t.2)
  rw [project_twice]
  change marginal q (f ∘ Prod.snd) (y,z) = _
  rw [← project_twice q Prod.snd f]
  let p := marginal q Prod.snd
  have ht := marginal_sum p f (fun t => if t = (y,z) then 1 else 0)
  rw [← (Equiv.prodAssoc Bool Y Z).symm.sum_comp
    (fun t => p t * (if f t = (y,z) then 1 else 0))] at ht
  conv_rhs at ht => rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simpa only [Equiv.prodAssoc_symm_apply, f, Prod.mk.eta, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true] using ht

include h in
theorem split_branch (b : Bool) :
    branch (splitLaw q) b = splitLaw (marginal q dropBit) := by
  funext z
  have he : marginal (marginal q dropBit) Prod.snd z.2 =
      2 * marginal q Prod.snd ((b,z.2.1),z.2.2) := by
    rw [forget_bit, h, two_mul]
    cases b <;> simp only [h]
  unfold branch splitLaw
  rw [he, project_twice, project_twice]
  simp only [Function.comp_def, dropBit]
  ring

private theorem branch_cost (p : X × (Bool × Y) × Z → ℝ) :
    kl (branch q false) (branch p false) + kl (branch q true) (branch p true) = 2 * kl q p := by
  unfold kl
  simp only [Fintype.sum_prod_type, branch, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
    Fintype.sum_bool, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

include h in
theorem split_branch_cost :
    kl (branch q false) (splitLaw (marginal q dropBit)) +
      kl (branch q true) (splitLaw (marginal q dropBit)) = 2 * kl q (splitLaw q) := by
  simpa only [split_branch q h] using branch_cost q (splitLaw q)

end UniversalClique.FiniteScore
