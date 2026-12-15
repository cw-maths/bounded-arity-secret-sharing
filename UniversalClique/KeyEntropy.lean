module

public import UniversalClique.KeyProduct

/-!
# Entropy of finite key observations

Use natural logarithms for comparison with the likelihood bounds.
Each individual coordinate includes the public observation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

def entropy {Y : Type} [Fintype Y] (q : Y → ℝ) : ℝ :=
  - ∑ y, q y * Real.log (q y)

def coord {I W X : Type} (i : I) (z : W × (I → X)) : W × X :=
  (z.1, z.2 i)

end UniversalClique.FiniteScore
