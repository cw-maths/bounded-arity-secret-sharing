module

public import UniversalClique.Sample

/-!
# Size and slack of the lower helper sets

The total signed count is deterministic. The success event bounds each
label's deviation by its occupancy over the entire walk.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset

variable {k : ℕ}

theorem level_size (i : Stage k) (w : Sample k) (b : Bool) :
    (∑ z, level i.val w b z) + 1 = (threshold i : ℤ) := by
  have hc : (∑ j : Stage k, if j.val < i.val then (1 : ℤ) else 0) = i.val := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (Prefix.card_first (b := stages k) i.isLt.le)
  have hs : (∑ j : Stage k, if j.val < i.val then (1 : ℤ) else -1) =
      2 * (i.val : ℤ) - stages k := by
    have he (j : Stage k) : (if j.val < i.val then (1 : ℤ) else -1) =
        2 * (if j.val < i.val then (1 : ℤ) else 0) - 1 := by split <;> norm_num
    simp only [he, sum_sub_distrib, ← mul_sum, hc, sum_const, card_univ,
      Stage, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h : (modulus k : ℤ) * depth k = 2 * stages k := by exact_mod_cast (twice_stages k).symm
  unfold level
  rw [sum_add_distrib, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, hs, sum_const, card_univ,
    Label, Fintype.card_fin, nsmul_eq_mul, threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  linarith only [h]

theorem level_bounds (i : Stage k) (w : ↥(good k)) (b : Bool) (z : Label k) :
    0 < level i.val w.val b z ∧ level i.val w.val b z < 2 * (depth k : ℤ) := by
  have c : count w.val b z < depth k := (mem_filter.mp w.property).2 b z
  let a := fun j : Stage k => if w.val (b,j) = z then (1 : ℤ) else 0
  let t := fun j : Stage k => if w.val (b,j) = z then
    (if j.val < i.val then (1 : ℤ) else -1) else 0
  have ha : (∑ j, a j) = (count w.val b z : ℤ) := by
    simp [a, count]
  have lo : -(∑ j, a j) ≤ ∑ j, t j := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    dsimp [t, a]
    split_ifs <;> omega
  have hi : (∑ j, t j) ≤ ∑ j, a j := by
    apply sum_le_sum
    intro j _
    dsimp [t, a]
    split_ifs <;> omega
  change 0 < (depth k : ℤ) + ∑ j, t j ∧ (depth k : ℤ) + ∑ j, t j < 2 * (depth k : ℤ)
  omega

end UniversalClique.Walk
