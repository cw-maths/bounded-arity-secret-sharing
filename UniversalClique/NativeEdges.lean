module

public import UniversalClique.NativeView
public import UniversalClique.NativeRecords

/-!
# Keeping every other native edge

Move a given upper-triangular pair to the two live slots. Every
other retained pair has at least one endpoint in the past. In
particular we never retain the reverse orientation of the tested edge.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair

variable {d R n D : ℕ} {W P S : Type} (m : Data W P S) (f : Slots n D ↪ Slots 1 R)

def target (i : Fin n) := f (.inl (live D i))

def liveBlock (s : Mode) (ij : Pair n) (z : Sample W P R) :=
  block m z.1 (z.2 (target f ij.1)) (z.2 (target f ij.2)) s.1 s.2

def edges [Inhabited S] (z : Sample W P R) (ij : Pair n) : Tile S :=
  if ij.1 < ij.2 then tile (liveBlock m f (true,true) ij z) else default

variable (hd : d ≤ R) (π : Equiv.Perm (Slots 1 R))
    (hfix : ∀ x, SlotPast d x → π x = x)

include hfix in
theorem move_prior (z : Sample W P R) : prior m hd (move π z) = prior m hd z := by
  have he : (fun a => (move π z).2 (base hd a)) = (fun a => z.2 (base hd a)) :=
    funext fun a => congrArg z.2 (hfix _ (base_past hd a))
  rw [prior,he]
  rfl

include hfix in
theorem move_vertex (i : Fin n) (x : Slots 1 R) (hi : π (target f i) = x)
    (z : Sample W P R) : vertices m hd f (move π z) i = atSlot m hd z x := by
  have he : (fun a => (move π z).2 (base hd a)) = (fun a => z.2 (base hd a)) :=
    funext fun a => congrArg z.2 (hfix _ (base_past hd a))
  have hx : (move π z).2 (f (.inl (live D i))) = z.2 x := congrArg z.2 hi
  rw [vertices,he,hx]
  rfl

variable {m} [DecidableEq P] [Inhabited S] {s : Mode} {z z' : Sample W P R}

theorem retained_edges {i j : Fin n} (hij : i < j)
    (hi : π (target f i) = .inl (live R 0)) (hj : π (target f j) = .inr (live R 0))
    (ho : ∀ x, x ≠ .inl (live D i) → x ≠ .inl (live D j) →
      SlotPast (d+(D+1)*n) (π (f x)))
    (hr : records (sampleMarks (panel m s)) (d+(D+1)*n) z =
      records (sampleMarks (panel m s)) (d+(D+1)*n) z')
    (a : Pair n) (ha : a ≠ (i,j)) :
    edges m f (move π z) a = edges m f (move π z') a := by
  by_cases h : a.1 < a.2
  · have other (k : Fin n) (h₁ : k ≠ i) (h₂ : k ≠ j) :
        SlotPast (d+(D+1)*n) (π (target f k)) :=
      ho _ (fun he => h₁ (congrArg Prod.snd (Sum.inl.inj he)))
        (fun he => h₂ (congrArg Prod.snd (Sum.inl.inj he)))
    have covered (k : Fin n) : SlotPast (d+(D+1)*n) (π (target f k)) ∨
        π (target f k) = .inl (live R 0) ∨ π (target f k) = .inr (live R 0) := by
      by_cases h₁ : k = i
      · exact Or.inr (Or.inl (h₁.symm ▸ hi))
      by_cases h₂ : k = j
      · exact Or.inr (Or.inr (h₂.symm ▸ hj))
      exact Or.inl (other k h₁ h₂)
    rw [edges,edges,ite_eq_left h,ite_eq_left h]
    apply congrArg tile
    change Agree m z z' (π (target f a.1)) (π (target f a.2)) true true
    by_cases hb : a.2 = i ∨ a.2 = j
    · refine (from_records hr _ _ (covered a.2) (other a.1 ?_ ?_)).flip
      · intro he
        rcases hb with hb|hb
        · exact h.ne (he.trans hb.symm)
        exact ha (Prod.ext he hb)
      rcases hb with hb|hb
      · exact ((h.trans_eq hb).trans hij).ne
      exact (h.trans_eq hb).ne
    exact from_records hr _ _ (covered a.1)
      (other a.2 (fun e => hb (.inl e)) (fun e => hb (.inr e)))
  simp only [edges,ite_eq_right h]

end UniversalClique.Native
