module

public import UniversalClique.ReplicaAddress
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-!
# Replica permutations for a conditionally independent reference

Each site draws a zero copy and D additional copies from the same
conditional law. The public value is fixed when exchanging the zero
copy and a fresh copy at all sites outside a retained set. Applying
the exchange to the observations just permutes their addresses.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset

abbrev Space (I W X : Type) (D : ℕ) := W × (I → Option (Fin D) → X)

variable {I W X Y : Type} {D : ℕ} [Fintype I] (r : W → ℝ) (p : W → I → X → ℝ)

def product (z : Space I W X D) : ℝ :=
  r z.1 * ∏ i, ∏ c, p z.1 i (z.2 i c)

def read (f : Bool → W → (I → Option X) → Y) (b : Bool) (a : Address I D)
    (z : Space I W X D) : Y := f b z.1 (fun i => (a i).map (z.2 i))

theorem product_nn (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x)
    (z : Space I W X D) : 0 ≤ product r p z :=
  mul_nonneg (hr _) (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hp _ _ _)

theorem product_sum [DecidableEq I] [Fintype W] [Fintype X]
    (hr1 : ∑ w, r w = 1) (hp1 : ∀ w i, ∑ x, p w i x = 1) :
    ∑ z : Space I W X D, product r p z = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun w _ => ?_) hr1
  simp only [product, ← mul_sum]
  rw [← Fintype.prod_sum (κ := fun _ : I => Option (Fin D) → X)
    (fun i f => ∏ c, p w i (f c))]
  simp only [← Fintype.prod_sum (κ := fun _ : Option (Fin D) => X)
    (fun _ => p w _), hp1, prod_const_one, mul_one]

theorem product_swap [DecidableEq I] (f : Bool → W → (I → Option X) → Y)
    (S : Finset I) (d : Fin D) :
    ∃ σ : Equiv.Perm (Space I W X D), (∀ z, product r p (σ z) = product r p z) ∧
      ∀ b a z, read f b a (σ z) = read f b (move S d a) z := by
  let τ (i : I) : Equiv.Perm (Option (Fin D)) :=
    if i ∈ S then Equiv.refl _ else Equiv.swap none (some d)
  let e (z : Space I W X D) : Space I W X D := (z.1,fun i c => z.2 i (τ i c))
  have he : Function.Involutive e := by
    intro z
    refine Prod.ext rfl ?_
    funext i c
    by_cases hi : i ∈ S <;> simp [e,τ,hi]
  refine ⟨⟨e,e,he,he⟩,?_,?_⟩
  · intro z
    change product r p (e z) = _
    refine congrArg (r z.1 * ·) (prod_congr rfl fun i _ => ?_)
    exact Equiv.prod_comp (τ i) (fun c => p z.1 i (z.2 i c))
  intro b a z
  change read f b a (e z) = _
  apply congrArg (f b z.1)
  funext i
  cases ha : a i <;> by_cases hi : i ∈ S <;> simp [e,τ,hi,move,ha]

end UniversalClique.Replica
