module

public import UniversalClique.Padding
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Logic.Encodable.Basic

/-!
# Lifting an access structure to many overlapping copies

Use two data positions per original participant and two control positions
per data position. A control pattern specifies a set of earlier data.
All patterns have the same size. With exactly that pattern present, the
remaining test is a copy of the original rule on fresh data.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.JointLift

open BoundedArity Finset

abbrev Data (P : Type) [Fintype P] := Fin (2 * Fintype.card P)
abbrev Players (P : Type) [Fintype P] := Data P ⊕ (Data P × Bool)
abbrev Start (P : Type) [Fintype P] := {A : Finset (Data P) // A.card < Fintype.card P}

variable {P : Type} [Fintype P]

theorem card_players (P : Type) [Fintype P] : Fintype.card (Players P) = 6 * Fintype.card P := by
  simp only [Players, Data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

def data (i : Data P) : Players P := Sum.inl i

def earlier (A : Finset (Data P)) : Finset (Players P) := A.image data

def control (A : Start P) (i : Data P) : Players P :=
  Sum.inr (i, decide (i ∈ A.val))

def base (A : Start P) : Finset (Players P) := earlier A.val ∪ univ.image (control A)

variable [Encodable P]

/-- List the original players in increasing code order and assign them to
the first available data positions in increasing order. -/
def pick (A : Start P) : P ↪ ↥(univ \ A.val : Finset (Data P)) := by
  letI : LinearOrder P := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have h : Fintype.card P ≤ (univ \ A.val : Finset (Data P)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := A.property
    omega
  exact ((monoEquivOfFin P rfl).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb h)).trans
    ((univ \ A.val : Finset (Data P)).orderIsoOfFin rfl).toEquiv.toEmbedding

def slot (A : Start P) (i : P) : Data P := (pick A i).val

theorem fresh (A : Start P) (i : P) : slot A i ∉ A.val :=
  (mem_sdiff.mp (pick A i).property).2

def key (A : Start P) (i : P) : Players P := data (slot A i)

def coalition (A : Start P) (T : Finset P) : Finset (Players P) :=
  base A ∪ T.image (key A)

def rule (auth : Finset P → Prop) (U : Finset (Players P)) : Prop :=
  ∃ (A : Start P) (T : Finset P), auth T ∧ coalition A T ⊆ U

theorem matching {A B : Start P} {S T : Finset P}
    (h : coalition A S ⊆ coalition B T) : A = B := by
  apply Subtype.ext
  ext i
  have hc : control A i ∈ coalition B T :=
    h (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  simpa [coalition, base, earlier, key, data, control, eq_comm] using hc

theorem key_mem (A : Start P) (T : Finset P) (i : P) :
    key A i ∈ coalition A T ↔ i ∈ T := by
  have inj : Function.Injective (slot A) :=
    fun _ _ he => (pick A).injective (Subtype.ext he)
  simp [coalition, base, earlier, key, data, control, fresh, inj.eq_iff]

theorem exact_copy (a : AccessStructure P) (A : Start P) (T : Finset P) :
    rule a.Authorized (coalition A T) ↔ a.Authorized T := by
  constructor
  · rintro ⟨B,S,hs,h⟩
    obtain rfl := matching h
    apply a.upward_closed _ hs
    exact fun i hi => (key_mem _ _ i).mp (h ((key_mem _ _ i).mpr hi))
  · exact fun ht => ⟨A,T,ht,Subset.rfl⟩

theorem base_private (a : AccessStructure P) (A : Start P) : ¬ rule a.Authorized (base A) := by
  simpa [coalition] using (mt (exact_copy a A ∅).mp a.empty_unauthorized)

def access (a : AccessStructure P) (hp : 0 < Fintype.card P) : AccessStructure (Players P) where
  Authorized := rule a.Authorized
  upward_closed := by
    rintro U V h ⟨A,T,ht,hsub⟩
    exact ⟨A,T,ht,hsub.trans h⟩
  empty_unauthorized := by
    rintro ⟨A,T,ht,h⟩
    apply base_private a A
    exact ⟨A,T,ht,h.trans (empty_subset _)⟩
  univ_authorized :=
    ⟨⟨∅,by simpa using hp⟩,univ,a.univ_authorized,subset_univ _⟩

end UniversalClique.JointLift
