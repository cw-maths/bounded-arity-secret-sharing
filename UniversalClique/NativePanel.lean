module

public import UniversalClique.NativeCross
public import UniversalClique.NativeDisplay

/-!
# Reading a projected block on the distinguished pair
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset
open scoped Classical

variable {W P S : Type} {R : ℕ} (m : Data W P S) (s : Mode)

def panel (w : W) (A B : Finset (P × Bool)) : Panel S :=
  (side m s.1 w A,side m s.2 w B,cross m s w A B)

theorem output_edge [Inhabited S] (z : Sample W P R) :
    output (edge (sampleMarks (panel m s)) 0 0 z) =
      block m z.1 (z.2 (.inl (live R 0))) (z.2 (.inr (live R 0))) s.1 s.2 := by
  simp only [edge,sampleMarks,physical,point,map_singleton,panel]
  change output (_,_,cross m s z.1 {(z.2 (.inl (live R 0)),false)}
    {(z.2 (.inr (live R 0)),false)}) = _
  rw [cross_single,output_single]
  rfl

end UniversalClique.Native
