module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Addresses of replica observations

Each index is absent, uses its zero copy, or uses one of the positive
copies. A move exchanges the zero copy and a fresh positive copy at
each index outside the retained set.
-/

@[expose] public section

namespace UniversalClique.Replica

open Finset

abbrev Address (I : Type) (D : ℕ) := I → Option (Option (Fin D))

variable {I : Type} {D : ℕ}

def zeros [Fintype I] (a : Address I D) : Finset I :=
  univ.filter fun i => a i = some none

def Old (d : ℕ) (a : Address I D) : Prop :=
  ∀ i r, a i = some (some r) → r.val < d

def move [DecidableEq I] (S : Finset I) (d : Fin D) (a : Address I D) : Address I D :=
  fun i => if i ∈ S then a i else (a i).map (Equiv.swap none (some d))

theorem old_mono {a : Address I D} {d e : ℕ} (h : d ≤ e) (ha : Old d a) :
    Old e a := fun i r hr => lt_of_lt_of_le (ha i r hr) h

@[simp] theorem mem_zeros [Fintype I] {a : Address I D} (i : I) :
    i ∈ zeros a ↔ a i = some none := by simp [zeros]

variable [DecidableEq I] (S : Finset I) (d : Fin D)

theorem move_twice : Function.Involutive (move S d) := by
  intro a
  funext i
  by_cases hi : i ∈ S
  · simp [move,hi]
  · cases he : a i <;> simp [move,hi,he]

private theorem keep_positive {a : Address I D} {i : I} {r : Fin D}
    (ha : Old d.val a) (hr : a i = some (some r)) :
    move S d a i = some (some r) := by
  have hn : r ≠ d := (Fin.lt_def.mpr (ha i r hr)).ne
  simp [move,hr,Equiv.swap_apply_def,hn]

theorem fix_move [Fintype I] {a : Address I D} (ha : Old d.val a) (hs : zeros a ⊆ S) :
    move S d a = a := by
  funext i
  cases he : a i with
  | none => simp [move,he]
  | some x =>
    cases x with
    | none => simp [move,he,hs ((mem_zeros i).mpr he)]
    | some r => exact keep_positive S d ha he

theorem move_old {a : Address I D} (ha : Old d.val a) :
    Old (d.val + 1) (move S d a) := by
  intro i r hr
  by_cases hi : i ∈ S
  · have h : a i = some (some r) := by simpa [move,hi] using hr
    exact Nat.lt_succ_of_lt (ha i r h)
  cases he : a i with
  | none => simp [move,hi,he] at hr
  | some x =>
    cases x with
    | none =>
      have h : d = r := by simpa [move,hi,he] using hr
      rw [← h]
      exact Nat.lt_succ_self _
    | some b =>
      rw [keep_positive S d ha he] at hr
      exact Nat.lt_succ_of_lt (ha i r (he.trans hr))

theorem move_zeros [Fintype I] {a : Address I D} (ha : Old d.val a) :
    zeros (move S d a) = zeros a ∩ S := by
  ext i
  rw [mem_zeros,mem_inter,mem_zeros]
  by_cases hi : i ∈ S
  · simp [move,hi]
  cases he : a i with
  | none => simp [move,hi,he]
  | some x =>
    cases x with
    | none => simp [move,hi,he]
    | some r => simp [keep_positive S d ha he]

end UniversalClique.Replica
