module

public import BoundedArity.Band.MiddleSets
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Indexing the ordinary blocks and the copies attached to middle sets

The left summand indexes ordinary blocks, including a distinguished block
for the pad. Each right summand indexes all the copies of one middle set.
-/

@[expose] public section

namespace BoundedArity.Band

variable {P : Type*} [DecidableEq P] {M : Finset (Finset P)} {r lo hi : ℕ}
  (A : MiddleAllocation M r lo hi)

abbrev BlockIndex := Fin (ceiling r (hi - lo) - ∑ V ∈ M, A.weight V) ⊕
    (Σ V : M, Fin (A.weight V.val))

theorem total_lt_ceiling : (∑ V ∈ M, A.weight V) < ceiling r (hi - lo) := by
  have h := A.total
  unfold ceiling
  unfold codimension at h
  omega

theorem blockIndex_card : Fintype.card (BlockIndex A) = ceiling r (hi - lo) := by
  classical
  simp only [BlockIndex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_coe_sort M A.weight]
  have h := total_lt_ceiling A
  omega

def blockLabel : BlockIndex A → Option (Finset P)
  | .inl _ => none
  | .inr ⟨V, _⟩ => some V.val

def padIndex : BlockIndex A := .inl ⟨0, by have h := total_lt_ceiling A; omega⟩

@[simp] theorem blockLabel_padIndex : blockLabel A (padIndex A) = none := rfl

theorem mem_of_blockLabel_eq_some {i : BlockIndex A} {V : Finset P}
    (h : blockLabel A i = some V) : V ∈ M := by
  cases i with
  | inl j => cases h
  | inr j =>
    have heq : j.1.val = V := Option.some.inj h
    exact heq ▸ j.1.property

theorem exists_blockLabel_eq_some {V : Finset P} (hV : V ∈ M) :
    ∃ i : BlockIndex A, blockLabel A i = some V :=
  ⟨.inr ⟨⟨V, hV⟩, ⟨0, A.positive V hV⟩⟩, rfl⟩

/-- A labeled block containing U loses one dimension at middle sizes. -/
def deficient (U : Finset P) : BlockIndex A → Prop
  | .inl _ => False
  | .inr ⟨V, _⟩ => U ⊆ V.val

instance (U : Finset P) (i : BlockIndex A) : Decidable (deficient A U i) := by
  cases i with
  | inl j => exact isFalse id
  | inr j => exact inferInstanceAs (Decidable (U ⊆ j.1.val))

theorem deficient_iff (U : Finset P) (i : BlockIndex A) :
    deficient A U i ↔ ∃ V, blockLabel A i = some V ∧ U ⊆ V := by
  cases i with
  | inl j => simp [deficient, blockLabel]
  | inr j => simp [deficient, blockLabel]

theorem count_deficient_eq_sum (U : Finset P) :
    (Finset.univ.filter (deficient A U)).card = ∑ V ∈ M with U ⊆ V, A.weight V := by
  classical
  calc
    _ = ∑ i : BlockIndex A, if deficient A U i then 1 else 0 :=
      (Finset.sum_boole (deficient A U) Finset.univ).symm
    _ = ∑ V : M, if U ⊆ V.val then A.weight V.val else 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      have hord (j : Fin (ceiling r (hi - lo) - ∑ V ∈ M, A.weight V)) :
          ¬ deficient A U (.inl j) := id
      simp only [ite_eq_right (hord _), Finset.sum_const_zero, zero_add]
      apply Finset.sum_congr rfl
      intro V _
      by_cases h : U ⊆ V.val
      · have hs (j : Fin (A.weight V.val)) : deficient A U (.inr ⟨V, j⟩) := h
        simp [hs, h]
      · have hs (j : Fin (A.weight V.val)) : ¬ deficient A U (.inr ⟨V, j⟩) := h
        simp [hs, h]
    _ = ∑ V ∈ M, if U ⊆ V then A.weight V else 0 :=
      Finset.sum_coe_sort M (fun V => if U ⊆ V then A.weight V else 0)
    _ = _ := (Finset.sum_filter _ _).symm

theorem count_deficient_middle {U : Finset P} (hU : U ∈ M) :
    (Finset.univ.filter (deficient A U)).card = codimension r hi U.card :=
  (count_deficient_eq_sum A U).trans (A.supersets U hU)

theorem count_deficient_large (hsmall : ∀ V ∈ M, V.card ≤ hi)
    {U : Finset P} (hU : hi < U.card) :
    (Finset.univ.filter (deficient A U)).card = 0 := by
  classical
  rw [count_deficient_eq_sum]
  apply Finset.sum_eq_zero
  intro V hV
  obtain ⟨hVM, hUV⟩ := Finset.mem_filter.mp hV
  exact ((hU.not_ge) ((Finset.card_le_card hUV).trans (hsmall V hVM))).elim

end BoundedArity.Band
