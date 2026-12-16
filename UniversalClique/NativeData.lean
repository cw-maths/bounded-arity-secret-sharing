module

public import UniversalClique.GridWindow
public import UniversalClique.NativeDisclosure

/-!
# Finite native observations with two endpoint statuses

A table can encode a whole list of rounded likelihoods in a single entry.
The two flags indicate whether the corresponding zero copies are available.
Diagonal entries include unary observations. We store both directions of
a pair so that no symmetry assumption on its presentation is needed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open ArrayModel Grid ArmRepair

abbrev Data (W P S : Type) := W → P → P → Bool → Bool → S
abbrev Cell (S : Type) := S × S
abbrev Block (S : Type) := Bool → Bool → Cell S
abbrev Arm (S : Type) := Cell S × Cell S
abbrev Tile (S : Type) := Mark (Arm S) (Cell S)

variable {W P S : Type} (m : Data W P S) (w : W) (x y : P)

def cell (a b : Bool) : Cell S := (m w x y a b, m w y x b a)

def block (a b : Bool) : Block S :=
  fun u v => cell m w x y (u && a) (v && b)

def tile (r : Block S) : Tile S :=
  ((r false false,r true false),(r false false,r false true),r true true)

end UniversalClique.Native
