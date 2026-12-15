module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounding the effect of a shared arm

Finite algebra behind the pair estimate of Section 1, Step 4. The
orthogonality and projection identities are hypotheses here. Deriving them
from conditional independence of the arms is a separate obligation.
-/

@[expose] public section

namespace UniversalClique.ArmEnergy

open scoped BigOperators

variable {X I : Type*} [Fintype X] [Fintype I]

/-- The energy of the separate orthogonal projections cannot exceed the
energy of the original function. This version allows zero-mass atoms. -/
theorem bessel (p F : X → ℝ) (b : I → X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (orth : ∀ i j, i ≠ j → (∑ x, p x * (b i x * b j x)) = 0)
    (proj : ∀ i, (∑ x, p x * (F x * b i x)) = ∑ x, p x * b i x ^ 2) :
    (∑ i, ∑ x, p x * b i x ^ 2) ≤ ∑ x, p x * F x ^ 2 := by
  classical
  let S := fun x => ∑ i, b i x
  have dist (g : X → ℝ) :
      (∑ x, p x * (g x * S x)) = ∑ i, ∑ x, p x * (g x * b i x) := by
    simp only [S, Finset.mul_sum]
    exact Finset.sum_comm
  have hFS : (∑ x, p x * (F x * S x)) = ∑ i, ∑ x, p x * b i x ^ 2 := by
    rw [dist]
    exact Finset.sum_congr rfl fun i _ => proj i
  have hSS : (∑ x, p x * (S x * S x)) = ∑ i, ∑ x, p x * b i x ^ 2 := by
    rw [dist]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ x, p x * (b i x * S x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_comm (S x)]
      _ = _ := by
        rw [dist, Finset.sum_eq_single i]
        · simp only [pow_two]
        · intro j _ hji
          exact orth i j hji.symm
        · simp
  have h :
      (∑ x, (p x * (F x * S x) + p x * (F x * S x) - p x * (S x * S x))) ≤
        ∑ x, p x * F x ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    nlinarith only [mul_nonneg (hp x) (sq_nonneg (F x - S x))]
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hFS, hSS,
    add_sub_cancel_right] using h

/-- A pair correction expressed as the mean product of two centered
projections is bounded below by minus half the sum of their energies. -/
theorem pair_correction (p u v : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    -(2 * (∑ x, p x * (u x * v x))) ≤
      (∑ x, p x * u x ^ 2) + ∑ x, p x * v x ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  nlinarith only [mul_nonneg (hp x) (sq_nonneg (u x + v x))]

/-- Aggregate the pair error on ordered distinct pairs. If each row
has energy at most E, and the diagonal costs at most D per site, the
total error relative to the full square is at most n(E + D). -/
theorem distinct_pair_sum [DecidableEq I] (c : I → ℝ) (pair e : I → I → ℝ)
    (E D : ℝ) (he : ∀ i, 0 ≤ e i i)
    (hrow : ∀ i, (∑ j, e i j) ≤ E) (hdiag : ∀ i, c i ^ 2 ≤ D)
    (hpair : ∀ i j, i ≠ j → 2 * (c i * c j - pair i j) ≤ e i j + e j i) :
    (∑ i, c i) ^ 2 - (Fintype.card I : ℝ) * (E + D) ≤
      ∑ i, ∑ j, if i = j then 0 else pair i j := by
  have hs :
      (∑ i, ∑ j, 2 * (c i * c j - (if i = j then 0 else pair i j))) ≤
        ∑ i, ∑ j, (e i j + e j i + (if i = j then 2 * D else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      nlinarith only [he i, hdiag i]
    · simpa only [ite_eq_right h, add_zero] using hpair i j h
  have hswap : (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j := Finset.sum_comm
  have hsum : (∑ i, ∑ j, e i j) ≤ (Fintype.card I : ℝ) * E := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i))
  have hd : (∑ i : I, ∑ j : I, if i = j then 2 * D else 0) =
      (Fintype.card I : ℝ) * (2 * D) := by
    simp [nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hswap, hd] at hs
  nlinarith only [hs, hsum]

end UniversalClique.ArmEnergy
