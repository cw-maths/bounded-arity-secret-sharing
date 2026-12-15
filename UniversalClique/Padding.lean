module

public import UniversalClique.Scheme
public import UniversalClique.Rule
public import Mathlib.Data.Nat.Find

/-!
# Padding the physical family

The family is fixed before the threshold constant is chosen. Restriction
discards only the added participants. The underlying probability space,
secret and original share variables are unchanged.
-/

@[expose] public section

namespace UniversalClique

open scoped ENNReal
open BoundedArity

section Extend

variable {P Q : Type} [Fintype P] [DecidableEq P] [DecidableEq Q]

/-- Embed a coalition among the original participants. -/
def old (Q : Type) [DecidableEq Q] (A : Finset P) : Finset (P ⊕ Q) :=
  A.image Sum.inl

/-- An added singleton grants access. Otherwise test the original rule. -/
def extend (auth : Finset P → Prop) (B : Finset (P ⊕ Q)) : Prop :=
  (∃ q : Q, Sum.inr q ∈ B) ∨ auth (Finset.univ.filter fun p => Sum.inl p ∈ B)

omit [DecidableEq P] [DecidableEq Q] in
theorem extend_old (auth : Finset P → Prop) (Q : Type) [DecidableEq Q]
    [DecidableEq P] (A : Finset P) :
    extend auth (old Q A) ↔ auth A := by
  have he : (Finset.univ.filter fun p => Sum.inl p ∈ old Q A) = A := by
    ext p
    simp [old]
  rw [extend, he]
  simp [old]

/-- Restrict a realized deal by forgetting all shares on the right. -/
def restrictDeal (d : Deal (P ⊕ Q)) : Deal P where
  Ω := d.Ω
  countableΩ := d.countableΩ
  μ := d.μ
  secret := d.secret
  fair := d.fair
  Alphabet p := d.Alphabet (.inl p)
  countableAlphabet p := d.countableAlphabet (.inl p)
  share p := d.share (.inl p)

omit [Fintype P] [DecidableEq P] [DecidableEq Q] in
theorem total_restrict [Fintype P] [Fintype Q] (d : Deal (P ⊕ Q)) :
    (restrictDeal d).total ≤ d.total := by
  unfold Deal.total
  rw [Fintype.sum_sum_type]
  exact le_add_right le_rfl

theorem perfect_restrict {d : Deal (P ⊕ Q)} {auth : Finset P → Prop}
    (h : d.Perfect (extend auth)) : (restrictDeal d).Perfect auth := by
  have back (A : Finset P) :
      ∀ j : old Q A, ∃ i : A, Sum.inl i.val = j.val := by
    intro j
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp j.property
    exact ⟨⟨p,hp⟩, he⟩
  constructor
  · intro A ha
    choose idx eqn using back A
    let f : (∀ i : A, (restrictDeal d).Alphabet i.val) →
        (∀ j : old Q A, d.Alphabet j.val) :=
      fun v j => (eqn j) ▸ (show d.Alphabet (.inl (idx j).val) from v (idx j))
    apply (h.1 (old Q A) ((extend_old auth Q A).mpr ha)).preprocess f
    intro w
    funext j
    change (eqn j) ▸ (d.share (.inl (idx j).val) w) = d.share j.val w
    have transport (a b : P ⊕ Q) (e : a = b) :
        e ▸ (d.share a w) = d.share b w := by cases e; rfl
    exact transport _ _ (eqn j)
  · intro A ha
    let f : (∀ j : old Q A, d.Alphabet j.val) →
        (∀ i : A, (restrictDeal d).Alphabet i.val) :=
      fun v i => v ⟨Sum.inl i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
    exact (h.2 (old Q A) (mt (extend_old auth Q A).mp ha)).postprocess f

/-- Proper monotonicity survives adding singleton grants. -/
def extendAccess [Fintype Q] (a : AccessStructure P) : AccessStructure (P ⊕ Q) where
  Authorized := extend a.Authorized
  upward_closed := by
    intro A B h
    rintro (⟨q, hq⟩ | ha)
    · exact Or.inl ⟨q, h hq⟩
    · exact Or.inr (a.upward_closed
        (fun p hp => Finset.mem_filter.mpr
          ⟨Finset.mem_univ p, h (Finset.mem_filter.mp hp).2⟩) ha)
  empty_unauthorized := by simp [extend, a.empty_unauthorized]
  univ_authorized := by exact Or.inr (by simpa using a.univ_authorized)

end Extend

def coreAccess (k : ℕ) (hk : 2 ≤ k) : AccessStructure (Participant k) where
  Authorized := authorized (canonicalCodec k)
  upward_closed := authorized_mono _
  empty_unauthorized := empty_unauthorized _
  univ_authorized := univ_authorized _ hk

def blockSize (k : ℕ) := 30 * k * 2 ^ (12 * k)
def blockIndex (n : ℕ) := Nat.findGreatest (fun k => blockSize k ≤ n) n

theorem block_fits (n : ℕ) : blockSize (blockIndex n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => blockSize k ≤ n)
    (Nat.zero_le n) (by simp [blockSize])

theorem index_le_size (k : ℕ) : k ≤ blockSize k := by
  unfold blockSize
  exact le_trans (by omega : k ≤ 30 * k) (Nat.le_mul_of_pos_right _ (by positivity))

theorem index_large {n k : ℕ} (h : blockSize k ≤ n) : k ≤ blockIndex n :=
  Nat.le_findGreatest (P := fun i => blockSize i ≤ n) ((index_le_size k).trans h) h

theorem next_too_large (n : ℕ) : n < blockSize (blockIndex n + 1) := by
  by_contra! h
  have := index_large h
  omega

theorem bounded_ratio {k : ℕ} (hk : 2 ≤ k) :
    blockSize (k + 1) ≤ 6144 * blockSize k := by
  unfold blockSize
  rw [Nat.mul_add 12 k 1, Nat.mul_one, pow_add]
  calc
    _ = (30 * (k + 1) * 4096) * 2 ^ (12 * k) := by ring
    _ ≤ (6144 * (30 * k)) * 2 ^ (12 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

abbrev People (n : ℕ) :=
  Participant (blockIndex n) ⊕ Fin (n - blockSize (blockIndex n))

theorem card_people (n : ℕ) : Fintype.card (People n) = n := by
  rw [Fintype.card_sum, card_participant, Fintype.card_fin]
  exact Nat.add_sub_of_le (block_fits n)

noncomputable def family (n : ℕ) (A : Finset (People n)) : Prop :=
  extend (authorized (canonicalCodec (blockIndex n))) A

/-- The rule used by the asymptotic target is a proper access structure
as soon as the first block fits. -/
def familyAccess (n : ℕ) (hn : blockSize 2 ≤ n) : AccessStructure (People n) :=
  extendAccess (coreAccess (blockIndex n) (index_large hn))

theorem family_correct (n : ℕ) (hn : blockSize 2 ≤ n) :
    (familyAccess n hn).Authorized = family n := rfl

end UniversalClique
