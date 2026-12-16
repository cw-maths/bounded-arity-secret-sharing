module

public import UniversalClique.NativePrivate
public import UniversalClique.NativeKeyArray

/-!
# The exact outside set of the sampled native experiment

The first prefix and the past rows of the second sample are real
outsiders. No unused reservoir key or synthetic role has to be disclosed
to perform the split comparison.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset
open scoped Classical

abbrev Selection (P E : Type) (k R : ℕ) := AssignmentKeys P E k × Assignment 1 R P

variable {d n D R k : ℕ} {P E : Type} (hd : d ≤ R)
  (f : Slots n D ↪ Slots 1 R) (l : ℕ) (j : Selection P E k R)

def selected := clique j.1 f j.2

def outsiders : Finset (Fin k) :=
  (univ.image fun a => j.1 (.inl (j.2 (base hd a)))) ∪
    ((univ.filter (Past l)).image fun x => j.1 (.inl (j.2 (f (.inl x)))))

theorem outside_base (a : Base d) :
    j.1 (.inl (j.2 (base hd a))) ∈ outsiders hd f l j :=
  mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)

theorem outside_row (x : Index n D) (hx : Past l x) :
    j.1 (.inl (j.2 (f (.inl x)))) ∈ outsiders hd f l j :=
  mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩)

theorem selected_disjoint (hf : Placed d f) :
    Disjoint (selected f j) (outsiders hd f l j) := by
  apply disjoint_left.mpr
  intro y hy hb
  rcases mem_union.mp hb with hb|hb
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact key_outside j.1 f j.2 (fun i hi => hf.disjoint hd a ⟨_,hi.symm⟩) hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  refine key_outside j.1 f j.2 (fun i hi => ?_) hy
  have he : x = live D i := Sum.inl.inj (f.injective hi)
  obtain ⟨_,he',_⟩ := (mem_filter.mp hx).2
  rw [he] at he'
  cases he'

theorem selection_nonempty [Fintype P] [Fintype E]
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k) :
    Nonempty (Selection P E k R) :=
  ⟨(Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa using hk : Fintype.card (P ⊕ E) ≤ Fintype.card (Fin k)))),
    Classical.choice (assignment_nonempty (by simpa using hP))⟩

end UniversalClique.Native
