module

public import UniversalClique.KeyWeights

/-!
# Two branches of a law with a fair bit

Forgetting the bit gives one common alphabet for both branch laws.
Each branch doubles the mass at the corresponding bit value.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

variable {X Y Z : Type}

def dropBit (z : X × (Bool × Y) × Z) : X × Y × Z := (z.1,z.2.1.2,z.2.2)

def branch (q : X × (Bool × Y) × Z → ℝ) (b : Bool) (z : X × Y × Z) : ℝ :=
  2 * q (z.1,(b,z.2.1),z.2.2)

end UniversalClique.FiniteScore
