module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Restricting a product law by rectangular events

Exchange one group of coordinates between two copies. The exchange
preserves their product weight and the event that both samples satisfy
the restriction. This proves the independence identity without dividing
by the event mass, even when that mass is zero.
-/

@[expose] public section

namespace UniversalClique.ArrayModel

open Finset

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

/-- On a rectangular restriction the two functions need only respect
their respective sets of coordinates on the restricted domain. -/
theorem swap_product_of (p : I → T → ℝ) (r : (I → T) → Prop) [DecidablePred r]
    (a : I → Prop) [DecidablePred a] (f g : (I → T) → ℝ)
    (hr : ∀ x y, r x → r y → r (fun i => if a i then x i else y i))
    (hf : ∀ x y, r x → r y → f (fun i => if a i then x i else y i) = f x)
    (hg : ∀ x y, r x → r y → g (fun i => if a i then x i else y i) = g y) :
    (∑ y, (∏ i, p i (y i)) * (if r y then f y * g y else 0)) *
      (∑ y, (∏ i, p i (y i)) * (if r y then (1 : ℝ) else 0)) =
    (∑ y, (∏ i, p i (y i)) * (if r y then f y else 0)) *
      (∑ y, (∏ i, p i (y i)) * (if r y then g y else 0)) := by
  let mix := fun (x y : I → T) i => if a i then x i else y i
  let swap := fun z : (I → T) × (I → T) => (mix z.1 z.2, mix z.2 z.1)
  have undo (x y : I → T) : mix (mix x y) (mix y x) = x := by
    funext i
    by_cases h : a i <;> simp [h, mix]
  have inv : Function.Involutive swap := by
    rintro ⟨x,y⟩
    exact Prod.ext (undo x y) (undo y x)
  let e : ((I → T) × (I → T)) ≃ ((I → T) × (I → T)) := ⟨swap, swap, inv, inv⟩
  have weights (x y : I → T) :
      (∏ i, p i (mix x y i)) * (∏ i, p i (mix y x i)) =
        (∏ i, p i (x i)) * (∏ i, p i (y i)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : a i <;> simp [mix, h, mul_comm]
  conv_lhs => rw [sum_mul]; simp only [mul_sum]
  conv_rhs => rw [sum_mul]; simp only [mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨x,y⟩
  rw [show e (x,y) = (mix x y,mix y x) from rfl]
  dsimp only
  have hrect : r (mix x y) ∧ r (mix y x) ↔ r x ∧ r y := by
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(undo x y) ▸ (show r (mix (mix x y) (mix y x)) from hr _ _ h k),
        (undo y x) ▸ (show r (mix (mix y x) (mix x y)) from hr _ _ k h)⟩
    · rintro ⟨h,k⟩
      exact ⟨hr x y h k, hr y x k h⟩
  by_cases h : r x ∧ r y
  · obtain ⟨h₁,h₂⟩ := hrect.mpr h
    have ef : f (mix x y) = f x := hf x y h.1 h.2
    have eg : g (mix x y) = g y := hg x y h.1 h.2
    simp only [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left h₁, ite_eq_left h₂, ef, eg, mul_one]
    rw [mul_mul_mul_comm, mul_right_comm _ _ (∏ i, p i (mix y x i)), weights]
  · have h' := mt hrect.mp h
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, ← ite_and,
      ite_eq_right (mt And.symm h), ite_eq_right (mt And.symm h')]

/-- Disjoint tests factor under a product weight restricted to a
rectangular event. No normalization of the coordinate weights is required. -/
theorem swap_product (p : I → T → ℝ) (r : (I → T) → Prop) [DecidablePred r]
    (a : I → Prop) [DecidablePred a] (f g : (I → T) → ℝ)
    (hr : ∀ x y, r x → r y → r (fun i => if a i then x i else y i))
    (hf : ∀ x y : I → T, f (fun i => if a i then x i else y i) = f x)
    (hg : ∀ x y : I → T, g (fun i => if a i then x i else y i) = g y) :
    (∑ y, (∏ i, p i (y i)) * (if r y then f y * g y else 0)) *
      (∑ y, (∏ i, p i (y i)) * (if r y then (1 : ℝ) else 0)) =
    (∑ y, (∏ i, p i (y i)) * (if r y then f y else 0)) *
      (∑ y, (∏ i, p i (y i)) * (if r y then g y else 0)) :=
  swap_product_of p r a f g hr (fun x y _ _ => hf x y) (fun x y _ _ => hg x y)

end UniversalClique.ArrayModel
