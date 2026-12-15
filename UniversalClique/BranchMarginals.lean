module

public import UniversalClique.BitBranch
public import UniversalClique.Semantics

/-!
# Observations of the two secret branches

Retain a common tuple of observations in both branches. The mass of
a projected observation in a branch is twice its joint mass with that
bit. Privacy equates these projected masses and fairness makes both
branches probability laws.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped ENNReal Classical

variable {Ω X Y Z V : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (μ : PMF Ω) (x : Ω → X) (s : Ω → Bool) (y : Ω → Y) (z : Ω → Z)

def full (w : Ω) : X × (Bool × Y) × Z := (x w,(s w,y w),z w)

/-- A projection can have any codomain, even one without a finite
enumeration. -/
theorem branch_mass (b : Bool) (f : X × Y × Z → V) (v : V) :
    marginal (branch (weights (μ.map (full x s y z))) b) f v =
      2 * weights (μ.map (fun w => (s w,f (x w,y w,z w)))) (b,v) := by
  let obs := fun t : X × (Bool × Y) × Z => (t.2.1.1,f (dropBit t))
  have h := weights_map (μ.map (full x s y z)) obs
  rw [PMF.map_comp] at h
  change _ = 2 * weights (μ.map (obs ∘ full x s y z)) (b,v)
  rw [← h]
  cases b <;> simp [marginal, Fintype.sum_prod_type, branch, obs, dropBit, mul_sum, mul_ite]

theorem branch_private (f : X × Y × Z → V) (h : Private μ s (fun w => f (x w,y w,z w))) :
    marginal (branch (weights (μ.map (full x s y z))) false) f =
      marginal (branch (weights (μ.map (full x s y z))) true) f := by
  funext v
  rw [branch_mass, branch_mass]
  exact congrArg (fun a : ℝ≥0∞ => 2 * a.toReal) ((private_iff_atoms μ s _).mp h v)

theorem full_private (h : Private μ s (fun w => (y w,z w))) :
    ∀ a b, marginal (weights (μ.map (full x s y z))) Prod.snd ((false,a),b) =
      marginal (weights (μ.map (full x s y z))) Prod.snd ((true,a),b) := by
  intro a b
  rw [weights_map, PMF.map_comp]
  have h' := (private_iff_atoms μ s _).mp h (a,b)
  apply congrArg ENNReal.toReal
  simpa only [PMF.map_apply, Function.comp_apply, full, Prod.mk.injEq, and_assoc] using h'

theorem branch_sum (h : ∀ b : Bool, μ.map s b = 1 / 2) (b : Bool) :
    ∑ a, branch (weights (μ.map (full x s y z))) b a = 1 := by
  have he := branch_mass μ x s y z b (fun _ => ()) ()
  have hm : μ.map (fun w => (s w,())) (b,()) = 1 / 2 := by
    rw [← h b, PMF.map_apply, PMF.map_apply]
    apply tsum_congr
    intro w
    by_cases hw : b = s w <;> simp [hw]
  simpa [marginal, weights, hm, ENNReal.toReal_div] using he

end UniversalClique.FiniteScore
