module

public import UniversalClique.GridWindow

/-!
# Placing a vertex sample inside the edge reservoir

Use both sides of the original prefix as the fixed background. A
single placement works for all pairs. To test a particular pair,
exchange its images with the two distinguished slots. This fixes the
background pointwise, and every other vertex and reservoir slot of
the second sample stays inside the extended prefix.
-/

@[expose] public section

namespace UniversalClique.Grid

variable {n D d R : ℕ}

abbrev Base (d : ℕ) := Fin d ⊕ Fin d

def SlotPast (d : ℕ) : Slots 1 R → Prop
  | .inl x => Past d x
  | .inr x => Past d x

theorem SlotPast.mono {x : Slots 1 R} {e : ℕ} (h : SlotPast d x) (hle : d ≤ e) :
    SlotPast e x := by
  cases x <;> exact past_mono hle h

def sideBase (hd : d ≤ R) : Fin d ↪ Index 1 R where
  toFun r := (some (r.castLE hd),0)
  inj' := by
    intro i j he
    have h : i.castLE hd = j.castLE hd := Option.some.inj (congrArg Prod.fst he)
    exact Fin.ext (congrArg (@Fin.val R) h)

def base (hd : d ≤ R) : Base d ↪ Slots 1 R :=
  (sideBase hd).sumMap (sideBase hd)

theorem base_past (hd : d ≤ R) (a : Base d) : SlotPast d (base hd a) := by
  cases a with
  | inl i => exact ⟨i.castLE hd,rfl,i.isLt⟩
  | inr j => exact ⟨j.castLE hd,rfl,j.isLt⟩

theorem mem_range_base (hd : d ≤ R) (x : Slots 1 R) :
    x ∈ Set.range (base hd) ↔ SlotPast d x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact base_past hd a
  cases x with
  | inl x =>
    rintro ⟨r,hr,hl⟩
    exact ⟨.inl ⟨r.val,hl⟩,congrArg Sum.inl (Prod.ext hr.symm (Subsingleton.elim _ _))⟩
  | inr x =>
    rintro ⟨r,hr,hl⟩
    exact ⟨.inr ⟨r.val,hl⟩,congrArg Sum.inr (Prod.ext hr.symm (Subsingleton.elim _ _))⟩

def Placed (d : ℕ) (f : Slots n D ↪ Slots 1 R) : Prop :=
  ∀ x, ¬ SlotPast d (f x) ∧ SlotPast (d+(D+1)*n) (f x)

theorem placement (h : d+(D+1)*n ≤ R) :
    ∃ f : Slots n D ↪ Slots 1 R, Placed d f := by
  obtain ⟨g,hg⟩ := spare_slots h
  refine ⟨g.sumMap g,?_⟩
  rintro (x|x) <;> exact hg x

theorem Placed.disjoint {f : Slots n D ↪ Slots 1 R} (hf : Placed d f) (hd : d ≤ R)
    (a : Base d) : base hd a ∉ Set.range f := by
  rintro ⟨x,hx⟩
  exact (hf x).1 (hx.symm ▸ base_past hd a)

theorem SlotPast.ne_row {x : Slots 1 R} (hx : SlotPast d x) :
    x ≠ .inl (live R 0) := by
  rintro rfl
  obtain ⟨_,h,_⟩ := hx
  cases h

theorem SlotPast.ne_col {x : Slots 1 R} (hx : SlotPast d x) :
    x ≠ .inr (live R 0) := by
  rintro rfl
  obtain ⟨_,h,_⟩ := hx
  cases h

theorem Placed.perm {f : Slots n D ↪ Slots 1 R} (hf : Placed d f) (i j : Fin n)
    (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Slots 1 R),
      (∀ x, SlotPast d x → π x = x) ∧
      π (f (.inl (live D i))) = .inl (live R 0) ∧
      π (f (.inl (live D j))) = .inr (live R 0) ∧
      ∀ x, x ≠ .inl (live D i) → x ≠ .inl (live D j) →
        SlotPast (d+(D+1)*n) (π (f x)) := by
  let a : Slots n D := .inl (live D i)
  let b : Slots n D := .inl (live D j)
  let l : Slots 1 R := .inl (live R 0)
  let r : Slots 1 R := .inr (live R 0)
  have hab : f a ≠ f b := fun h => hij (congrArg Prod.snd (Sum.inl.inj (f.injective h)))
  refine ⟨(Equiv.swap (f a) l).trans (Equiv.swap (f b) r),?_,?_,?_,?_⟩
  · intro x hx
    have hne (u) : x ≠ f u := fun he => (hf u).1 (he ▸ hx)
    rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hne a) hx.ne_row,
      Equiv.swap_apply_of_ne_of_ne (hne b) hx.ne_col]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hf b).2.ne_row.symm (by simp [r])]
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hab.symm (hf b).2.ne_row,
      Equiv.swap_apply_left]
  intro x ha hb
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (f.injective.ne ha) (hf x).2.ne_row,
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne hb) (hf x).2.ne_col]
  exact (hf x).2

end UniversalClique.Grid
