module

public import UniversalClique.Prefix

/-!
# Revealed and retained positions in the wide experiment

For a prefix length r in {0,...,k-1}, reveal positions [0,r) and keep
the following k positions. A permutation is applied to both sets together.
-/

@[expose] public section

namespace UniversalClique.Prefix

open Finset

variable {k : ℕ}

/-- Map each local key to its position just beyond the revealed prefix. -/
def after (r : Fin k) : Fin k ↪ Fin (4*k) where
  toFun i := ⟨r.val + i.val, by omega⟩
  inj' := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem after_free (r : Fin k) (i : Fin k) : after r i ∉ first (4*k) r.val := by
  simp [first, after]

/-- The keys seen after revealing the prefix and observing local keys in A. -/
def before (r : Fin k) (A : Finset (Fin k)) :=
  first (4*k) r.val ∪ A.map (after r)

theorem before_card (r : Fin k) (A : Finset (Fin k)) :
    (before r A).card = A.card + r.val := by
  have hd : Disjoint (first (4*k) r.val) (A.map (after r)) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact after_free r i hx
  rw [before, card_union_of_disjoint hd, card_map, card_first (by omega), add_comm]

theorem after_notMem (r : Fin k) (A : Finset (Fin k)) (i : Fin k) (hi : i ∉ A) :
    after r i ∉ before r A := by
  simp [before, after_free, hi]

theorem after_free_map (r : Fin k) (π : Equiv.Perm (Fin (4*k))) (i : Fin k) :
    ((after r).trans π.toEmbedding) i ∉ (first (4*k) r.val).map π.toEmbedding := by
  change π.toEmbedding (after r i) ∉ _
  rw [mem_map']
  exact after_free r i

theorem before_map (r : Fin k) (A : Finset (Fin k)) (π : Equiv.Perm (Fin (4*k))) :
    (first (4*k) r.val).map π.toEmbedding ∪ A.map ((after r).trans π.toEmbedding) =
      (before r A).map π.toEmbedding := by
  rw [before, map_union, map_map]

end UniversalClique.Prefix
