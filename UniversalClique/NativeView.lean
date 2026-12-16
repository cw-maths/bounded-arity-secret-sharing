module

public import UniversalClique.NativePanelCongr
public import UniversalClique.NativeVertices

/-!
# What the projected endpoint records determine

A live slot supplies only its prescribed status. Either endpoint may
appear next to an old slot, but the distinguished pair itself never
appears in the prediction data.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid FiniteScore Finset

variable {W P S : Type} {d R : ℕ} {m : Data W P S} {z z' : Sample W P R}

def prior (m : Data W P S) (hd : d ≤ R) (z : Sample W P R) :=
  back m z.1 (fun a => z.2 (base hd a))

def atSlot (m : Data W P S) (hd : d ≤ R) (z : Sample W P R) (i : Slots 1 R) :=
  feature m z.1 (fun a => z.2 (base hd a)) (z.2 i)

private theorem old_agree {hd : d ≤ R} (h : prior m hd z = prior m hd z')
    {x y : Slots 1 R} (hx : SlotPast d x) (hy : SlotPast d y) :
    Agree m z z' x y true true := by
  obtain ⟨i,rfl⟩ := (mem_range_base hd _).mpr hx
  obtain ⟨j,rfl⟩ := (mem_range_base hd _).mpr hy
  exact congrFun (congrFun h i) j

private theorem touch {hd : d ≤ R} {i : Slots 1 R} {a : Bool}
    (h : atSlot m hd z i a = atSlot m hd z' i a)
    {j : Slots 1 R} (hj : SlotPast d j) : Agree m z z' i j a true := by
  obtain ⟨k,rfl⟩ := (mem_range_base hd _).mpr hj
  exact congrFun (congrArg Prod.snd h) k

private theorem within_side {hd : d ≤ R} (h : prior m hd z = prior m hd z')
    {i : Slots 1 R} {a : Bool} (hi : atSlot m hd z i a = atSlot m hd z' i a)
    {x y : Slots 1 R} {b c : Bool}
    (hx : SlotPast d x ∨ (x = i ∧ b = a)) (hy : SlotPast d y ∨ (y = i ∧ c = a)) :
    Agree m z z' x y b c := by
  rcases hx with hx|⟨rfl,rfl⟩ <;> rcases hy with hy|⟨rfl,rfl⟩
  · exact (old_agree h hx hy).full _ _
  · exact ((touch hi hx).weaken _ _ (by cases c <;> simp) (.inr rfl)).flip
  · exact (touch hi hy).weaken _ _ (by cases b <;> simp) (.inr rfl)
  · exact congrArg Prod.fst hi

theorem projected_view (m : Data W P S) (s : Mode) (hd : d ≤ R)
    (z z' : Sample W P R) (h : prior m hd z = prior m hd z')
    (hl : atSlot m hd z (.inl (live R 0)) s.1 = atSlot m hd z' (.inl (live R 0)) s.1)
    (hr : atSlot m hd z (.inr (live R 0)) s.2 = atSlot m hd z' (.inr (live R 0)) s.2) :
    view (sampleMarks (panel m s)) 0 0 d z = view (sampleMarks (panel m s)) 0 0 d z' := by
  apply (view_eq _).mpr
  intro A B hv
  have left (x) (hx : x ∈ A) : Past d x.1 ∨ x = (live R 0,false) := by
    rcases hv with h|h
    · exact h.1 x hx
    exact Or.inl (h.1 x hx)
  have right (x) (hx : x ∈ B) : Past d x.1 ∨ x = (live R 0,false) := by
    rcases hv with h|h
    · exact Or.inl (h.2 x hx)
    exact h.2 x hx
  have la (x) (hx : x ∈ A) : SlotPast d (.inl x.1 : Slots 1 R) ∨
      ((.inl x.1 : Slots 1 R) = .inl (live R 0) ∧ (x.2 || s.1) = s.1) := by
    rcases left x hx with hp|rfl
    · exact Or.inl hp
    exact Or.inr ⟨rfl,rfl⟩
  have rb (x) (hx : x ∈ B) : SlotPast d (.inr x.1 : Slots 1 R) ∨
      ((.inr x.1 : Slots 1 R) = .inr (live R 0) ∧ (x.2 || s.2) = s.2) := by
    rcases right x hx with hp|rfl
    · exact Or.inl hp
    exact Or.inr ⟨rfl,rfl⟩
  refine panel_congr m s z z' A B (fun x hx y hy => within_side h hl (la x hx) (la y hy))
    (fun x hx y hy => within_side h hr (rb x hx) (rb y hy)) ?_
  intro x hx y hy
  rcases hv with hv|hv
  · exact within_side h hl (la x hx) (.inl (hv.2 y hy))
  exact within_side h hr (.inl (hv.1 x hx)) (rb y hy)

end UniversalClique.Native
