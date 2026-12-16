module

public import UniversalClique.NativeData
public import UniversalClique.NativePlacement

/-!
# Native vertex records in the second sample

A vertex keeps its own marks and its edges to the initial prefix.
The later sample discloses the complete array on the initial prefix
and the vertex records of its past rows. These extra rows enter only
through the public history and do not enlarge the live vertex alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid FiniteScore Finset
open scoped Classical

abbrev Back (d : ℕ) (S : Type) := Base d → Base d → Block S
abbrev Feature (d : ℕ) (S : Type) := Block S × (Base d → Block S)
abbrev Vertex (d : ℕ) (S : Type) := Bool → Feature d S
abbrev Display (d : ℕ) (S : Type) := Back d S × Vertex d S

instance displayFintype (d : ℕ) (S : Type) [Fintype S] : Fintype (Display d S) := by
  let _ : Fintype (Back d S) := inferInstance
  let _ : Fintype (Vertex d S) := inferInstance
  unfold Display
  infer_instance

variable {n d D R : ℕ} {W P S : Type} (m : Data W P S)

def back (w : W) (c : Base d → P) : Back d S :=
  fun i j => block m w (c i) (c j) true true

def feature (w : W) (c : Base d → P) (x : P) : Vertex d S :=
  fun a => (block m w x x a a, fun i => block m w x (c i) a true)

variable {α β Y : Type} [Inhabited Y]

def readOne (A : Finset α) (g : α → Y) : Y :=
  if h : ∃ x, A = {x} then g h.choose else default

private theorem readOne_singleton (x : α) (g : α → Y) : readOne {x} g = g x := by
  have h : ∃ a, ({x} : Finset α) = {a} := ⟨x,rfl⟩
  rw [readOne,dite_eq_left h]
  exact congrArg g (singleton_inj.mp h.choose_spec).symm

private theorem readOne_map (A : Finset α) (e : α ↪ β) (g : β → Y) :
    readOne (A.map e) g = readOne A (g ∘ e) := by
  by_cases h : ∃ x, A = {x}
  · obtain ⟨x,rfl⟩ := h
    rw [map_singleton,readOne_singleton,readOne_singleton]
    rfl
  have hm : ¬ ∃ x, A.map e = {x} := by
    rintro ⟨x,hx⟩
    exact h (card_eq_one.mp (by rw [← card_map (f := e),hx,card_singleton]))
  rw [readOne,dite_eq_right hm,readOne,dite_eq_right h]

private theorem readOne_congr {A : Finset α} {g g' : α → Y}
    (h : ∀ x ∈ A, g x = g' x) : readOne A g = readOne A g' := by
  by_cases he : ∃ x, A = {x}
  · obtain ⟨x,rfl⟩ := he
    rw [readOne_singleton,readOne_singleton]
    exact h x (mem_singleton_self _)
  rw [readOne,dite_eq_right he,readOne,dite_eq_right he]

variable [Inhabited S]

def b (u : W × (Base d → P)) (A _B : Finset (P × Bool)) : Display d S :=
  (back m u.1 u.2,readOne A fun x => feature m u.1 u.2 x.1)

variable (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R)

def history (l : ℕ) := outside (subMarks f (base hd) (b m)) l

def vertices (z : W × Assignment 1 R P) (i : Fin n) :=
  feature m z.1 (fun a => z.2 (base hd a)) (z.2 (f (.inl (live D i))))

theorem vertices_eq (i : Fin n) (z : W × Assignment 1 R P) :
    vertex (subMarks f (base hd) (b m)) Prod.snd i z = vertices m hd f z i := by
  simp only [vertex,subMarks,sampleMarks,b,physical,point,map_singleton,readOne_singleton]
  rfl

theorem history_back (l : ℕ) :
    Reads (history m hd f l) (fun z => back m z.1 (fun a => z.2 (base hd a))) := by
  intro z z' he
  have ho : Old l (∅ : Support n D) := by simp [Old]
  exact congrArg Prod.fst ((outside_eq _).mp he ∅ ∅ ho ho)

theorem history_feature (l : ℕ) (x : Index n D) (hx : Past l x) :
    Reads (history m hd f l) (fun z =>
      feature m z.1 (fun a => z.2 (base hd a)) (z.2 (f (.inl x)))) := by
  intro z z' he
  have ha : Old l ({(x,false)} : Support n D) := by
    intro y hy
    rw [mem_singleton.mp hy]
    exact hx
  have ho : Old l (∅ : Support n D) := by simp [Old]
  have h := congrArg Prod.snd ((outside_eq _).mp he _ _ ha ho)
  simp only [subMarks,sampleMarks,b,physical,map_singleton,readOne_singleton] at h
  exact h

theorem history_eq (l : ℕ) (z z' : W × Assignment 1 R P)
    (hb : back m z.1 (fun a => z.2 (base hd a)) = back m z'.1 (fun a => z'.2 (base hd a)))
    (hv : ∀ x : Index n D, Past l x →
      feature m z.1 (fun a => z.2 (base hd a)) (z.2 (f (.inl x))) =
      feature m z'.1 (fun a => z'.2 (base hd a)) (z'.2 (f (.inl x)))) :
    history m hd f l z = history m hd f l z' := by
  apply (outside_eq _).mpr
  intro A B hA _
  refine Prod.ext hb ?_
  simp only [subMarks,sampleMarks,b,physical,readOne_map]
  exact readOne_congr fun x hx => hv x.1 (hA x hx)

end UniversalClique.Native
