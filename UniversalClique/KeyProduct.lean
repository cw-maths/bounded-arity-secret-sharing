module

public import UniversalClique.FibreProjection
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A product of the individual key laws given the public observation

An observation records the same public tag on every subset. Coordinates
outside the selected set have a separate dummy value.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset

variable {I W X : Type}

def observe [DecidableEq I] (S : Finset I) (z : W × (I → X)) : W × (I → Option X) :=
  (z.1,fun i => if i ∈ S then some (z.2 i) else none)

def product [Fintype I] (r : W → ℝ) (p : W → I → X → ℝ) (z : W × (I → X)) : ℝ :=
  r z.1 * ∏ i, p z.1 i (z.2 i)

theorem observe_eq [DecidableEq I] (S : Finset I) (x y : W × (I → X)) :
    observe S x = observe S y ↔ x.1 = y.1 ∧ ∀ i ∈ S, x.2 i = y.2 i := by
  rw [observe,observe, Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_,fun h => ?_⟩
  · simpa only [ite_eq_left hi,Option.some.injEq] using congrFun h i
  · funext i
    by_cases hi : i ∈ S
    · simp [hi,h i hi]
    simp [hi]

theorem observe_mono [DecidableEq I] {S T : Finset I} (h : S ⊆ T) :
    Reads (observe T (W := W) (X := X)) (observe S) := by
  intro x y e
  rw [observe_eq] at e ⊢
  exact ⟨e.1,fun i hi => e.2 i (h hi)⟩

end UniversalClique.FiniteScore
