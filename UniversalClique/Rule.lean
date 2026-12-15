module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# The physical rule for universal clique tests

This file treats the finite combinatorics of Section 3.1.
A participant is a data site, guard, selector, or helper. The two helper
banks are distinguished by a Boolean. No external random choices or
auxiliary variables enter the participant type.

The access rule works for *any* bijective assignment of the two helper
sums to a group index and a subset of rows. The forward map of
'canonicalCodec' uses lexicographically ordered pairs and binary subsets.
-/

@[expose] public section

namespace UniversalClique

def rows (k : ℕ) : ℕ := 4 * k
def choices (k : ℕ) : ℕ := 2 ^ rows k
def width (k : ℕ) : ℕ := choices k ^ 3
def modulus (k : ℕ) : ℕ := choices k ^ 2
def depth (k : ℕ) : ℕ := rows k * choices k
def stages (k : ℕ) : ℕ := 2 * k * width k

theorem twice_stages (k : ℕ) : 2 * stages k = modulus k * depth k := by
  unfold stages modulus depth width rows
  ring

theorem code_size (k : ℕ) : modulus k * modulus k = width k * choices k := by
  unfold modulus width
  ring

abbrev Row (k : ℕ) := Fin (rows k)
abbrev Offset (k : ℕ) := Fin (width k)
abbrev Stage (k : ℕ) := Fin (stages k)
abbrev Label (k : ℕ) := Fin (modulus k)
abbrev Helper (k : ℕ) := Label k × Fin (2 * depth k)

/-- The four physical classes of participants. -/
abbrev Participant (k : ℕ) :=
  (Row k × Fin (2 * width k)) ⊕ (Row k × Offset k) ⊕ Stage k ⊕ (Bool × Helper k)

-- The ordinary nested-sum equality instance can exceed the default search size.
set_option synthInstance.maxSize 512 in
instance participantDecEq (k : ℕ) : DecidableEq (Participant k) := inferInstance

theorem card_participant (k : ℕ) :
    Fintype.card (Participant k) = 30 * k * 2 ^ (12 * k) := by
  simp only [Participant, Row, Offset, Stage, Label, Helper, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  unfold stages depth modulus width choices rows
  rw [show 12 * k = 4 * k * 3 by omega, Nat.pow_mul 2 (4 * k) 3]
  ring

variable {k : ℕ}

def data (p : Row k) (c : Fin (2 * width k)) : Participant k := .inl (p, c)
def guardAt (p : Row k) (z : Offset k) : Participant k := .inr (.inl (p, z))
def selector (i : Stage k) : Participant k := .inr (.inr (.inl i))
def helper (side : Bool) (x : Helper k) : Participant k := .inr (.inr (.inr (side, x)))

/-- The group and subset specified by two ordered modular sums. -/
abbrev Codec (k : ℕ) := (Label k × Label k) ≃ (Offset k × Finset (Row k))

/-- Number the rows from zero, starting with the least significant bit. -/
def binarySubset {b : ℕ} (x : Fin (2 ^ b)) : Finset (Fin b) :=
  Finset.univ.filter fun i => (BitVec.ofFin x).getLsbD i.val = true

theorem binarySubset_bijective (b : ℕ) : Function.Bijective (@binarySubset b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y hxy
  have h : BitVec.ofFin x = BitVec.ofFin y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have he : (⟨i, hi⟩ : Fin b) ∈ binarySubset x ↔ (⟨i, hi⟩ : Fin b) ∈ binarySubset y := by
      rw [hxy]
    simp only [binarySubset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Bool.eq_iff_iff.mpr he
  exact congrArg BitVec.toFin h

/-- First flatten a pair of residues, then divide by the number of subset choices. -/
def address (k : ℕ) : (Label k × Label k) ≃ (Offset k × Fin (choices k)) :=
  finProdFinEquiv.trans ((finCongr (code_size k)).trans finProdFinEquiv.symm)

/-- Only the proof of existence of an inverse for the binary subset map uses choice. -/
noncomputable def canonicalCodec (k : ℕ) : Codec k :=
  (address k).trans ((Equiv.refl _).prodCongr
    (Equiv.ofBijective _ (binarySubset_bijective (rows k))))

theorem canonicalCodec_apply (z : Label k × Label k) :
    canonicalCodec k z = ((address k z).1, binarySubset (address k z).2) := rfl

/-- A non-wrapping column. Its largest possible index is '2 * width k - 2'. -/
def column (z j : Offset k) : Fin (2 * width k) :=
  ⟨z.val + j.val, by omega⟩

def site (s : Row k → Offset k) (j : Offset k) (p : Row k) : Participant k :=
  data p (column (s p) j)

theorem site_injective (s : Row k → Offset k) {j j' : Offset k} {p p' : Row k}
    (h : site s j p = site s j' p') : j = j' ∧ p = p' := by
  simp only [site, data, Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, he⟩ := h
  have hv := congrArg Fin.val he
  exact ⟨Fin.ext (Nat.add_left_cancel hv), rfl⟩

/-- The helper threshold 'mD - t + 2i + 1' is 't + 2i + 1' since 'mD = 2t'. -/
def threshold (i : Stage k) : ℕ := stages k + 2 * i.val + 1

theorem threshold_eq (i : Stage k) :
    threshold i = modulus k * depth k - stages k + 2 * i.val + 1 := by
  rw [← twice_stages]
  unfold threshold
  omega

def bank (A : Finset (Participant k)) (side : Bool) : Finset (Helper k) :=
  Finset.univ.filter fun x : Helper k => helper side x ∈ A

@[simp] theorem mem_bank {A : Finset (Participant k)} {side : Bool} {x : Helper k} :
    x ∈ bank A side ↔ helper side x ∈ A := by
  simp [bank]

theorem bank_mono {A B : Finset (Participant k)} (h : A ⊆ B) (side : Bool) :
    bank A side ⊆ bank B side := fun _ hx => mem_bank.mpr (h (mem_bank.mp hx))

theorem modulus_pos (k : ℕ) : 0 < modulus k := by
  unfold modulus choices
  exact Nat.pow_pos (Nat.pow_pos (by decide))

/-- Label sums are taken modulo 'modulus k'. -/
def residue (H : Finset (Helper k)) : Label k :=
  ⟨(∑ x ∈ H, x.1.val) % modulus k, Nat.mod_lt _ (modulus_pos k)⟩

def requested (code : Codec k) (A : Finset (Participant k)) : Offset k × Finset (Row k) :=
  code (residue (bank A false), residue (bank A true))

/-- At least two distinct members of the selected subset satisfy the predicate. -/
def clique (g : Finset (Row k)) (present : Row k → Prop) : Prop :=
  ∃ p ∈ g, ∃ p' ∈ g, p ≠ p' ∧ present p ∧ present p'

theorem clique_mono {g : Finset (Row k)} {P Q : Row k → Prop} (h : ∀ p, P p → Q p) :
    clique g P → clique g Q := by
  rintro ⟨p, hp, q, hq, hne, h1, h2⟩
  exact ⟨p, hp, q, hq, hne, h p h1, h q h2⟩

def stageGrant (code : Codec k) (A : Finset (Participant k))
    (s : Row k → Offset k) (i : Stage k) : Prop :=
  threshold i ≤ (bank A false).card ∧ threshold i ≤ (bank A true).card ∧
    (threshold i < (bank A false).card ∨ threshold i < (bank A true).card ∨
      clique (requested code A).2 (fun p => site s (requested code A).1 p ∈ A))

def authorized (code : Codec k) (A : Finset (Participant k)) : Prop :=
  (∃ p z z', z ≠ z' ∧ guardAt p z ∈ A ∧ guardAt p z' ∈ A) ∨
    ∃ s : Row k → Offset k, (∀ p, guardAt p (s p) ∈ A) ∧
      ∃ i : Stage k, selector i ∈ A ∧ stageGrant code A s i

theorem stageGrant_mono (code : Codec k) {A B : Finset (Participant k)} (h : A ⊆ B)
    {s : Row k → Offset k} {i : Stage k} : stageGrant code A s i → stageGrant code B s i := by
  rintro ⟨h₀, h₁, hg⟩
  have le₀ := Finset.card_le_card (bank_mono h false)
  have le₁ := Finset.card_le_card (bank_mono h true)
  refine ⟨h₀.trans le₀, h₁.trans le₁, ?_⟩
  by_cases h₀' : threshold i < (bank B false).card
  · exact Or.inl h₀'
  by_cases h₁' : threshold i < (bank B true).card
  · exact Or.inr (Or.inl h₁')
  have he : ∀ side, bank A side = bank B side := by
    intro side
    apply Finset.eq_of_subset_of_card_le (bank_mono h side)
    cases side <;> omega
  have he' : requested code A = requested code B := by
    unfold requested
    rw [he false, he true]
  rcases hg with hlt | hlt | hc
  · exact (h₀' (hlt.trans_le le₀)).elim
  · exact (h₁' (hlt.trans_le le₁)).elim
  · rw [he'] at hc
    exact Or.inr (Or.inr (clique_mono (fun _ hp => h hp) hc))

theorem authorized_mono (code : Codec k) {A B : Finset (Participant k)} (h : A ⊆ B) :
    authorized code A → authorized code B := by
  rintro (⟨p, z, z', hne, hx, hy⟩ | ⟨s, hs, i, hi, hg⟩)
  · exact Or.inl ⟨p, z, z', hne, h hx, h hy⟩
  · exact Or.inr ⟨s, fun p => h (hs p), i, h hi, stageGrant_mono code h hg⟩

theorem empty_unauthorized (code : Codec k) : ¬ authorized code ∅ := by
  rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩) <;> exact Finset.notMem_empty _ h

theorem univ_authorized (code : Codec k) (hk : 2 ≤ k) : authorized code Finset.univ := by
  have hr : 0 < rows k := by unfold rows; omega
  have hw : 1 < width k := by
    unfold width choices
    exact Nat.one_lt_pow (by decide) (Nat.one_lt_pow hr.ne' (by decide))
  refine Or.inl ⟨⟨0, hr⟩, ⟨0, by omega⟩, ⟨1, hw⟩, ?_, Finset.mem_univ _, Finset.mem_univ _⟩
  exact fun e => Nat.zero_ne_one (congrArg Fin.val e)

/-- A single guard per row, a single selector, and otherwise arbitrary data and helpers. -/
structure FixedSelection (A : Finset (Participant k)) (s : Row k → Offset k)
    (i : Stage k) : Prop where
  guards : ∀ p z, guardAt p z ∈ A ↔ z = s p
  selectors : ∀ j, selector j ∈ A ↔ j = i

theorem FixedSelection.authorized_iff (code : Codec k) {A : Finset (Participant k)}
    {s : Row k → Offset k} {i : Stage k} (h : FixedSelection A s i) :
    authorized code A ↔ stageGrant code A s i := by
  constructor
  · rintro (⟨p, z, z', hn, hz, hz'⟩ | ⟨s', hs, j, hj, hg⟩)
    · exact (hn (((h.guards p z).mp hz).trans ((h.guards p z').mp hz').symm)).elim
    · have he : s' = s := funext fun p => (h.guards p _).mp (hs p)
      have hj' := (h.selectors j).mp hj
      rw [he, hj'] at hg
      exact hg
  · exact fun hg => Or.inr ⟨s, fun p => (h.guards p _).mpr rfl, i,
      (h.selectors i).mpr rfl, hg⟩

/-- At a lower endpoint any set of data sites remains private. -/
theorem FixedSelection.lower (code : Codec k) {A : Finset (Participant k)}
    {s : Row k → Offset k} {i : Stage k} (h : FixedSelection A s i)
    (hl : (bank A false).card < threshold i) : ¬ authorized code A := by
  intro ha
  exact (not_le_of_gt hl) (((h.authorized_iff code).mp ha).1)

/-- At exact middle counts the designated group implements the chosen clique,
regardless of any data outside this group. -/
theorem FixedSelection.middle (code : Codec k) {A : Finset (Participant k)}
    {s : Row k → Offset k} {i : Stage k} (h : FixedSelection A s i)
    (hsize : ∀ side, (bank A side).card = threshold i)
    {j : Offset k} {g : Finset (Row k)} (hc : requested code A = (j, g)) :
    authorized code A ↔ clique g (fun p => site s j p ∈ A) := by
  rw [h.authorized_iff code]
  simp [stageGrant, hsize, hc]

end UniversalClique
