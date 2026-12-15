module

public import UniversalClique.Rule

/-!
# Realizing every clique from a fixed pair of lower helper sets

For a given stage, reserve a helper of every possible label in each
bank. The remaining pool contains a set of size one below the threshold.
Adding just one fresh helper in each bank can now address any group and
any clique. These proofs are combinatorial. They do not yet construct
the random endpoints with the matching laws needed for the entropy budget.
-/

@[expose] public section

namespace UniversalClique

variable {k : ℕ}

/-- Each label is still available after the lower helpers have been selected. -/
def AllLabelsFree (H : Finset (Helper k)) : Prop :=
  ∀ z : Label k, ∃ x : Helper k, x ∉ H ∧ x.1 = z

theorem exists_lower_helpers (hk : 2 ≤ k) (i : Stage k) :
    ∃ H : Finset (Helper k), H.card + 1 = threshold i ∧ AllLabelsFree H := by
  have hd : 2 ≤ depth k := by
    have hc : 0 < choices k := Nat.pow_pos (by decide)
    exact le_trans (by unfold rows; omega : 2 ≤ rows k) (Nat.le_mul_of_pos_right _ hc)
  let reserve : Label k → Helper k := fun z => (z, ⟨0, by omega⟩)
  let taken := Finset.univ.image reserve
  have ht : taken.card ≤ modulus k := by
    calc
      _ ≤ (Finset.univ : Finset (Label k)).card := Finset.card_image_le
      _ = _ := by simp [Label]
  have hcount : (Finset.univ : Finset (Helper k)).card = 4 * stages k := by
    simp only [Finset.card_univ, Helper, Label, Fintype.card_prod, Fintype.card_fin]
    calc
      _ = 2 * (modulus k * depth k) := by ring
      _ = _ := by rw [← twice_stages]; ring
  have hmod : modulus k ≤ stages k := by
    have h := Nat.mul_le_mul_left (modulus k) hd
    rw [← twice_stages] at h
    omega
  have hpool : threshold i - 1 ≤ (Finset.univ \ taken).card := by
    apply le_trans _ (Finset.le_card_sdiff taken Finset.univ)
    rw [hcount]
    have hi : i.val < stages k := i.isLt
    unfold threshold
    omega
  obtain ⟨H, hH, hcard⟩ := Finset.exists_subset_card_eq hpool
  refine ⟨H, ?_, ?_⟩
  · rw [hcard]
    unfold threshold
    omega
  · intro z
    refine ⟨reserve z, ?_, rfl⟩
    intro hz
    exact (Finset.mem_sdiff.mp (hH hz)).2 (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)

/-- A fresh helper can make the modular sum equal to any prescribed label. -/
theorem AllLabelsFree.adjust {H : Finset (Helper k)} (h : AllLabelsFree H) (z : Label k) :
    ∃ x : Helper k, x ∉ H ∧ residue (insert x H) = z := by
  let u := (residue H).val
  let a : Label k := ⟨(z.val + modulus k - u) % modulus k, Nat.mod_lt _ (modulus_pos k)⟩
  obtain ⟨x, hx, hlabel⟩ := h a
  refine ⟨x, hx, Fin.ext ?_⟩
  change (∑ y ∈ insert x H, y.1.val) % modulus k = z.val
  rw [Finset.sum_insert hx, hlabel, ← Nat.add_mod_mod]
  change ((z.val + modulus k - u) % modulus k + u) % modulus k = z.val
  have hu : u < modulus k := (residue H).isLt
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]

abbrev DataSite (k : ℕ) := Row k × Fin (2 * width k)

/-- Exact physical coalition for fixed offsets, stage, helpers, and data. -/
def slice (s : Row k → Offset k) (i : Stage k) (H : Finset (Helper k))
    (A : Finset (DataSite k)) : Finset (Participant k) :=
  Finset.univ.filter fun x : Participant k =>
    (match x with
    | .inl d => decide (d ∈ A)
    | .inr (.inl g) => decide (g.2 = s g.1)
    | .inr (.inr (.inl j)) => decide (j = i)
    | .inr (.inr (.inr h)) => decide (h.2 ∈ H)) = true

/-- Add exactly the two indicated helper positions to the physical coalition. -/
def activate (A : Finset (Participant k)) (x y : Helper k) : Finset (Participant k) :=
  insert (helper false x) (insert (helper true y) A)

theorem slice_selection (s : Row k → Offset k) (i : Stage k) (H : Finset (Helper k))
    (A : Finset (DataSite k)) : FixedSelection (slice s i H A) s i := by
  constructor
  · intro p z
    simp [slice, guardAt]
  · intro j
    simp [slice, selector]

@[simp] theorem bank_slice (s : Row k → Offset k) (i : Stage k) (H : Finset (Helper k))
    (A : Finset (DataSite k)) (side : Bool) : bank (slice s i H A) side = H := by
  ext x
  simp [slice, helper]

theorem FixedSelection.activate {A : Finset (Participant k)}
    {s : Row k → Offset k} {i : Stage k} (h : FixedSelection A s i) (x y : Helper k) :
    FixedSelection (UniversalClique.activate A x y) s i := by
  constructor
  · intro p z
    simpa [UniversalClique.activate, guardAt, helper] using h.guards p z
  · intro j
    simpa [UniversalClique.activate, selector, helper] using h.selectors j

@[simp] theorem bank_activate_false (A : Finset (Participant k)) (x y : Helper k) :
    bank (activate A x y) false = insert x (bank A false) := by
  ext z
  simp [activate, helper]

@[simp] theorem bank_activate_true (A : Finset (Participant k)) (x y : Helper k) :
    bank (activate A x y) true = insert y (bank A true) := by
  ext z
  simp [activate, helper]

/-- The same lower selection works for every address. The two added helpers
can be chosen before the offsets and the data coalition are specified.
All data outside the target group are immaterial. -/
theorem two_helper_activation (code : Codec k) (hk : 2 ≤ k) (i : Stage k) :
    ∃ H : Finset (Helper k), H.card + 1 = threshold i ∧
      (∀ s A, ¬ authorized code (slice s i H A)) ∧
      ∀ (j : Offset k) (g : Finset (Row k)), ∃ x y : Helper k, x ∉ H ∧ y ∉ H ∧
        ∀ s A, authorized code (activate (slice s i H A) x y) ↔
          clique g (fun p => (p, column (s p) j) ∈ A) := by
  obtain ⟨H, hcard, hfree⟩ := exists_lower_helpers hk i
  refine ⟨H, hcard, ?_, ?_⟩
  · intro s A
    apply (slice_selection s i H A).lower code
    rw [bank_slice, ← hcard]
    exact Nat.lt_succ_self _
  · intro j g
    obtain ⟨x, hx, hresx⟩ := hfree.adjust (code.symm (j, g)).1
    obtain ⟨y, hy, hresy⟩ := hfree.adjust (code.symm (j, g)).2
    refine ⟨x, y, hx, hy, ?_⟩
    intro s A
    have h := (slice_selection s i H A).activate x y
    have hsize : ∀ side, (bank (activate (slice s i H A) x y) side).card = threshold i := by
      intro side
      cases side <;> simp [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, hcard]
    have hreq : requested code (activate (slice s i H A) x y) = (j, g) := by
      simp [requested, hresx, hresy]
    rw [h.middle code hsize hreq]
    simp [site, data, activate, helper, slice]

end UniversalClique
