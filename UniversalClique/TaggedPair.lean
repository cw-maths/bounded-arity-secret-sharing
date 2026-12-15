module

public import UniversalClique.EventScreens

/-!
# Pair laws that retain a shared label

The conditional mean of an opposite test multiplied by a test of the
pair label uses only the near vertex and its shared arm.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.TaggedPair

open RelativeEntropy

variable {Ω X V A L : Type} [Fintype Ω] [Fintype X]

def Side (p : Ω → ℝ) (l r : Ω → X) (label : Ω → L) (va : X → V × A) : Prop :=
  ∀ (g : X → ℝ) (h : L → ℝ), ∃ M : V × A → ℝ, ∀ f : X → ℝ,
    (∑ z, p z * (f (l z) * g (r z) * h (label z))) =
      ∑ w, marginal p l w * (f w * M (va w))

variable [Fintype V] [Fintype A] [Fintype L]

def Edge (p : Ω → ℝ) (l r : Ω → X) (label : Ω → L) (va vb : X → V × A)
    (w u : V → ℝ) (e : V → V → A × A × L → ℝ) : Prop :=
  ∀ f g : V × A → ℝ, ∀ h : L → ℝ,
    (∑ z, p z * (f (va (l z)) * g (vb (r z)) * h (label z))) =
      ∑ v, ∑ y, ∑ t, w v * u y * e v y t * (f (v,t.1) * g (y,t.2.1) * h t.2.2)

end UniversalClique.TaggedPair
