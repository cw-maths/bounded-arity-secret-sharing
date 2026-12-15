module

public import UniversalClique.ArrayLaw

/-!
# Integrating a side of a tested edge at fixed vertices
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (S : Finset (Fin m))

/-- The unnormalized integral over all edge draws yielding history a,
holding the vertices fixed. -/
def atHistory (v : Fin m → V) (a : History m V A L)
    (t : (Fin m × Fin m → A × A × L) → ℝ) : ℝ :=
  ∑ y, (∏ e, b.edges v e (y e)) *
    (if (records m V A L).hist S (b.draw v y) = a then t y else 0)

/-- Average of an increment test with the shared edge overwritten by e. -/
def side (i k : Fin m) (v : Fin m → V) (a : History m V A L) (e : A × A × L)
    (f : Increment m V A L → ℝ) : ℝ :=
  b.atHistory S v a (fun y => f ((records m V A L).inc S i
    (b.draw v (Function.update y (min i k,max i k) e)))) / b.atHistory S v a (fun _ => 1)

end UniversalClique.ArrayModel.Kernels
