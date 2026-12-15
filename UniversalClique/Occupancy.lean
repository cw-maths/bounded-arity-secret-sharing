module

public import UniversalClique.Sample
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Counting paths that do not exhaust any label

Each of two banks receives a sequence of independent, uniform labels.
For each bank-label pair we compute the exact sum of 2 raised to its
occupancy over all paths, then bound the sum over all pairs.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset


variable {k : ℕ}

private theorem modulus_pos (k : ℕ) : 0 < (modulus k : ℝ) := by
  unfold modulus choices
  positivity

/-- The moment for a fixed bank and label, summed over all walks. -/
theorem sum_weight (b : Bool) (z : Label k) :
    (∑ w : Sample k, (2 : ℝ) ^ count w b z) =
      (Fintype.card (Sample k) : ℝ) * (1 + (modulus k : ℝ)⁻¹) ^ stages k := by
  let f := fun (q : Bool × Stage k) (y : Label k) =>
    (2 : ℝ) ^ (if q.1 = b then (if y = z then 1 else 0) else 0 : ℕ)
  have hprod (w : Sample k) :
      (∏ q, f q (w q)) = (2 : ℝ) ^ count w b z := by
    unfold f
    rw [prod_pow_eq_pow_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [count]
  have hsum (q : Bool × Stage k) :
      (∑ y, f q y) = if q.1 = b then (modulus k : ℝ) + 1 else (modulus k : ℝ) := by
    by_cases h : q.1 = b
    · have hf (y : Label k) : f q y = 1 + (if y = z then 1 else 0 : ℝ) := by
        unfold f
        by_cases hy : y = z <;> norm_num [h, hy]
      simp only [hf, sum_add_distrib, Fintype.sum_ite_eq', sum_const, card_univ,
        nsmul_eq_mul, mul_one, Label, Fintype.card_fin, h, ite_true]
    · simp [f, h, Label]
  have hc : (Fintype.card (Sample k) : ℝ) = (modulus k : ℝ)^(2 * stages k) := by
    simp only [Sample, Stage, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow]
  have hm := modulus_pos k
  have he : (modulus k : ℝ) ^ (2 * stages k) *
      (1 + (modulus k : ℝ)⁻¹) ^ stages k =
      ((modulus k : ℝ) + 1) ^ stages k * (modulus k : ℝ) ^ stages k := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    rw [sq, mul_assoc, mul_add, mul_one, mul_inv_cancel₀ hm.ne', mul_comm]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum (κ := fun _ => Label k) f, Fintype.prod_prod_type,
    Fintype.prod_bool, hc, he]
  cases b <;> simp [hsum, Stage, mul_comm]

/-- For these parameters 4m(1+1/m)^t ≤ 2^D, where 2t = mD.
We use 2/3 ≤ log 2 ≤ 1 and D ≥ 32 times the row count. -/
theorem weight_bound (hk : 2 ≤ k) :
    4 * (modulus k : ℝ) * (1 + (modulus k : ℝ)⁻¹) ^ stages k ≤ (2 : ℝ) ^ depth k := by
  have hm := modulus_pos k
  have hlog₂ : (2 : ℝ) / 3 ≤ Real.log 2 := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log (1 + (modulus k : ℝ)⁻¹) ≤ (modulus k : ℝ)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (modulus k : ℝ)⁻¹ by positivity)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hml : Real.log (modulus k : ℝ) = 2 * (rows k : ℝ) * Real.log 2 := by
    unfold modulus choices
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have ht : (stages k : ℝ) * (modulus k : ℝ)⁻¹ = (depth k : ℝ) / 2 := by
    have h : 2 * (stages k : ℝ) = (modulus k : ℝ) * (depth k : ℝ) := by
      exact_mod_cast twice_stages k
    apply mul_right_cancel₀ hm.ne'
    rw [mul_assoc, inv_mul_cancel₀ hm.ne']
    linarith
  have hr : 8 ≤ rows k := by unfold rows; omega
  have hr' : 8 ≤ (rows k : ℝ) := by exact_mod_cast hr
  have hd : 32 * (rows k : ℝ) ≤ depth k := by
    suffices 32 * rows k ≤ depth k by exact_mod_cast this
    rw [depth, mul_comm 32]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 5 ≤ rows k by omega))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm.ne',
    Real.log_pow, Real.log_pow, h4, hml]
  linarith only [hr', hd, hu, ht, mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (rows k : ℝ) by positivity), mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (stages k : ℝ) by positivity), mul_le_mul_of_nonneg_left hlog₂
    (show 0 ≤ (depth k : ℝ) by positivity)]

/-- At least half the walks have every bank-label count strictly below depth.
Each failing walk contributes at least 2^D to the sum over all pairs. -/
theorem good_half (hk : 2 ≤ k) : Fintype.card (Sample k) ≤ 2 * (good k).card := by
  let bad : Finset (Sample k) := univ \ good k
  let W := fun (w : Sample k) (q : Bool × Label k) => (2 : ℝ) ^ count w q.1 q.2
  have hpoint (w : Sample k) (hw : w ∈ bad) : (2 : ℝ) ^ depth k ≤ ∑ q, W w q := by
    have hn := (mem_sdiff.mp hw).2
    simp only [good, mem_filter, mem_univ, true_and] at hn
    push Not at hn
    obtain ⟨b, z, he⟩ := hn
    calc
      _ ≤ W w (b, z) := pow_le_pow_right₀ (by norm_num) he
      _ ≤ _ := single_le_sum (fun q _ => by unfold W; positivity) (mem_univ _)
  have hs : (bad.card : ℝ) * (2 : ℝ)^depth k ≤
      2 * (modulus k : ℝ) * ((Fintype.card (Sample k) : ℝ) *
        (1 + (modulus k : ℝ)⁻¹) ^ stages k) := by
    calc
      _ = ∑ _ ∈ bad, (2 : ℝ) ^ depth k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ bad, ∑ q, W w q := sum_le_sum hpoint
      _ ≤ ∑ w, ∑ q, W w q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
          intro w _ _
          exact sum_nonneg fun q _ => by unfold W; positivity)
      _ = _ := by
        rw [sum_comm]
        simp only [W, sum_weight, sum_const, nsmul_eq_mul, card_univ,
          Fintype.card_prod, Fintype.card_bool, Label, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_ofNat]
  have hbad : 2 * bad.card ≤ Fintype.card (Sample k) := by
    suffices 2 * (bad.card : ℝ) ≤ (Fintype.card (Sample k) : ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ depth k by positivity)
    linarith only [hs, mul_le_mul_of_nonneg_left (weight_bound hk)
      (show (0 : ℝ) ≤ Fintype.card (Sample k) by positivity)]
  have he : bad.card + (good k).card = Fintype.card (Sample k) := by
    rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ (good k))]
  omega

end UniversalClique.Walk
