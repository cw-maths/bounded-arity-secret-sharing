module

public import UniversalClique.HistoryRecords

/-!
# Records of a finite labelled array

A site carries a vertex and its vector of outgoing arms. A full array
also carries one label for each unordered pair. Only the entries above
the diagonal are read. Unused slots permit fixed alphabets at all
history lengths.
-/

@[expose] public section

namespace UniversalClique.ArrayModel

abbrev Site (m : ℕ) (V A : Type) := V × (Fin m → A)
abbrev Outcome (m : ℕ) (V A L : Type) := (Fin m → Site m V A) × (Fin m × Fin m → L)
abbrev History (m : ℕ) (V A L : Type) :=
  (Fin m → Option (Site m V A)) × (Fin m × Fin m → Option L)
abbrev Increment (m : ℕ) (V A L : Type) := Site m V A × (Fin m → Option L)

variable {m : ℕ} {V A L : Type}

def label (i k : Fin m) (z : Outcome m V A L) := z.2 (min i k, max i k)

theorem label_comm (i k : Fin m) (z : Outcome m V A L) : label i k z = label k i z := by
  rw [label, label, min_comm, max_comm]

/-- Each inserted site contributes its own observation and exactly the
labels to the old sites. The pair label is recorded in both orientations. -/
def records (m : ℕ) (V A L : Type) : HistoryChain.Records m (Outcome m V A L)
    (History m V A L) (Increment m V A L) V A L where
  hist S z := (fun i => if i ∈ S then some (z.1 i) else none,
    fun e => if e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 then some (label e.1 e.2 z) else none)
  inc S i z := (z.1 i, fun k => if k ∈ S then some (label i k z) else none)
  vertex _ _ x := x.1.1
  arm _ _ k x := x.1.2 k
  label _ := label

private theorem mask_eq {I X : Type} (P : I → Prop) [DecidablePred P] (f g : I → X) :
    (fun i => if P i then some (f i) else none) =
       (fun i => if P i then some (g i) else none) ↔
      ∀ i, P i → f i = g i := by
  constructor
  · intro h i hi
    simpa [hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : P i
    · simp [hi, h i hi]
    · simp [hi]

theorem hist_eq (S : Finset (Fin m)) (z z' : Outcome m V A L) :
    (records m V A L).hist S z = (records m V A L).hist S z' ↔
      (∀ i ∈ S, z.1 i = z'.1 i) ∧
      (∀ i ∈ S, ∀ k ∈ S, i ≠ k → label i k z = label i k z') := by
  simp only [records, Prod.mk.injEq, mask_eq, Prod.forall, and_imp]
  exact and_congr_right fun _ => ⟨fun h i hi k => h i k hi, fun h i k hi => h i hi k⟩

theorem inc_eq (S : Finset (Fin m)) (i : Fin m) (z z' : Outcome m V A L) :
    (records m V A L).inc S i z = (records m V A L).inc S i z' ↔
      z.1 i = z'.1 i ∧ (∀ k ∈ S, label i k z = label i k z') := by
  simp only [records, Prod.mk.injEq, mask_eq]

theorem empty (m : ℕ) (V A L : Type) :
    ∃ a, ∀ z, (records m V A L).hist ∅ z = a := by
  exact ⟨(fun _ => none, fun _ => none), fun z => by simp [records]⟩

theorem single (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) (z z' : Outcome m V A L) :
    (records m V A L).hist (insert i S) z = (records m V A L).hist (insert i S) z' ↔
      (records m V A L).hist S z = (records m V A L).hist S z' ∧
      (records m V A L).inc S i z = (records m V A L).inc S i z' := by
  rw [hist_eq, hist_eq, inc_eq]
  simp only [Finset.forall_mem_insert]
  constructor
  · rintro ⟨⟨h₁,hS⟩,⟨⟨_,h₂⟩,hL⟩⟩
    exact ⟨⟨hS,fun j hj => (hL j hj).2⟩,
      h₁,fun k hk => h₂ k hk (fun e => hi (e.symm ▸ hk))⟩
  · rintro ⟨⟨hS,hL⟩,h₁,h₂⟩
    refine ⟨⟨h₁,hS⟩,⟨⟨fun h => (h rfl).elim,fun k hk _ => h₂ k hk⟩,
      fun j hj => ⟨fun _ => ?_,hL j hj⟩⟩⟩
    rw [label_comm j i, label_comm j i, h₂ j hj]

/-- Two additional sites contribute the two increments at the old
history and the label shared by the two new sites. -/
theorem double (S : Finset (Fin m)) (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (z z' : Outcome m V A L) :
    (records m V A L).hist (insert i (insert k S)) z =
      (records m V A L).hist (insert i (insert k S)) z' ↔
      (records m V A L).hist S z = (records m V A L).hist S z' ∧
      (records m V A L).joint S i k z = (records m V A L).joint S i k z' := by
  rw [single _ i (by simp [hi, hne]), single _ k hk]
  simp only [HistoryChain.Records.joint, Prod.mk.injEq, inc_eq, Finset.forall_mem_insert]
  change _ ↔ _ ∧ _ ∧ _ ∧ label i k z = label i k z'
  tauto

end UniversalClique.ArrayModel
