module

public import UniversalClique.NativeRecords
public import UniversalClique.NativeVertices

/-!
# Reading all vertices and the outside history at once

The first prefix is fixed by the permutation placing the tested pair.
The full records of that pair therefore see every vertex feature toward
the first prefix. This also covers the additional vertices whose features
form the public history.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid

variable {d R n D l : ℕ} {W P S : Type} {m : Data W P S} {s : Mode}
  [DecidableEq P] [Inhabited S]

theorem retained_eq (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (π : Equiv.Perm (Slots 1 R))
    (i j : Fin n) (hfix : ∀ x, SlotPast d x → π x = x)
    (hi : π (f (.inl (live D i))) = .inl (live R 0))
    (hj : π (f (.inl (live D j))) = .inr (live R 0))
    (hother : ∀ x, x ≠ .inl (live D i) → x ≠ .inl (live D j) →
      SlotPast (d+(D+1)*n) (π (f x))) {z z' : Sample W P R}
    (hr : records (sampleMarks (panel m s)) (d+(D+1)*n) z =
      records (sampleMarks (panel m s)) (d+(D+1)*n) z') :
    history m hd f l (move π z) = history m hd f l (move π z') ∧
    vertices m hd f (move π z) = vertices m hd f (move π z') := by
  have hb (a : Base d) : SlotPast (d+(D+1)*n) (π (base hd a)) := by
    rw [hfix _ (base_past hd a)]
    exact (base_past hd a).mono (Nat.le_add_right _ _)
  have hv (x : Index n D) :
      feature m (move π z).1 (fun a => (move π z).2 (base hd a)) ((move π z).2 (f (.inl x))) =
      feature m (move π z').1 (fun a => (move π z').2 (base hd a)) ((move π z').2 (f (.inl x))) := by
    let u := π (f (.inl x))
    have hu : SlotPast (d+(D+1)*n) u ∨ u = .inl (live R 0) ∨ u = .inr (live R 0) := by
      by_cases h : x = live D i
      · subst x
        exact .inr (.inl hi)
      by_cases h' : x = live D j
      · subst x
        exact .inr (.inr hj)
      exact .inl (hother _ (mt Sum.inl.inj h) (mt Sum.inl.inj h'))
    funext a
    exact Prod.ext ((from_self hr u hu).full a a) (funext fun b =>
      (from_records hr u _ hu (hb b)).full a true)
  refine ⟨history_eq m hd f l _ _ ?_ (fun x _ => hv x),funext fun i => hv (live D i)⟩
  exact funext fun a => funext fun b => from_records hr _ _ (.inl (hb a)) (hb b)

end UniversalClique.Native
