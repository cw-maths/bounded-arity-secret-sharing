module

public import UniversalClique.FiniteSwap
public import Mathlib.Tactic.FieldSimp

/-!
# Duplicating a bounded test with finitely many spare roles

Apply Cauchy–Schwarz to the sum of the copies. A uniform bound on
off-diagonal products suffices, with a loss of one over the number
of copies for the coincident indices.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

variable {Ω : Type} [Fintype Ω] {n : ℕ}

/-- Equal first moments against the other endpoint test allow averaging
without assuming that the copies are conditionally independent. -/
theorem duplicate (p : Ω → ℝ) (f : Fin n → Ω → ℝ) (t : Ω → ℝ) (a b : ℝ)
    (hn : 0 < n) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hf : ∀ i z, |f i z| ≤ 1) (ht : ∀ z, |t z| ≤ 1)
    (ha : ∀ i, (∑ z, p z * (f i z * t z)) = a)
    (hb : ∀ i j, i ≠ j → (∑ z, p z * (f i z * f j z)) ≤ b)
    (hb0 : 0 ≤ b) : a^2 ≤ b + 1 / (n : ℝ) := by
  let s := fun z => ∑ i, f i z
  have unit_sq (x : ℝ) (h : |x| ≤ 1) : x^2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have hmean : (∑ z, p z * (s z * t z)) = (n : ℝ) * a := by
    simp only [s, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair (i j : Fin n) :
      (∑ z, p z * (f i z * f j z)) ≤ b + if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (rfl : i = i)]
      refine le_trans ?_ (le_add_of_nonneg_left hb0)
      refine le_trans ?_ hp1.le
      exact sum_le_sum fun z _ => mul_le_of_le_one_right (hp z)
        (by rw [← sq]; exact unit_sq _ (hf i z))
    simpa only [ite_eq_right hij, add_zero] using hb i j hij
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  calc
    (n : ℝ)^2 * a^2 = (∑ z, p z * (s z * t z))^2 := by rw [hmean, mul_pow]
    _ ≤ ∑ z, p z * (s z * t z)^2 := Overlap.square_mean_le p _ hp hp1
    _ ≤ ∑ z, p z * (s z)^2 := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hp z)
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (unit_sq _ (ht z))
    _ = ∑ i, ∑ j, ∑ z, p z * (f i z * f j z) := by
      simp only [s, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      rw [mul_comm (f j z) (f i z)]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (b + if i = j then 1 else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = (n : ℝ)^2 * (b + 1 / (n : ℝ)) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
      field_simp

end UniversalClique.FiniteScore
