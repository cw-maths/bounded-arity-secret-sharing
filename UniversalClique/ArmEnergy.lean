module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounding the effect of a shared arm

Finite algebra behind the pair estimate of Section 1, Step 4. The final
theorem derives the orthogonality and projection identities from finite
conditional means and pairwise conditional independence.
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

/-- Finite conditional expectation specified by its integrals against
all tests of the observation. No division on null fibres is needed. -/
def IsMean {Y : Type*} (p F : X → ℝ) (obs : X → Y) (m : Y → ℝ) : Prop :=
  ∀ g : Y → ℝ, (∑ x, p x * (F x * g (obs x))) =
    ∑ x, p x * (m (obs x) * g (obs x))

/-- Given the vertex, observing a different arm does not change the
conditional mean of any test of arm j. This is the test-function form
of pairwise conditional independence. -/
def IndependentArms {V A : Type*} (p : X → ℝ) (v : X → V) (a : I → X → A) : Prop :=
  ∀ i j, i ≠ j → ∀ h : V × A → ℝ, ∃ m : V → ℝ,
    ∀ g : V × A → ℝ,
      (∑ x, p x * (h (v x, a j x) * g (v x, a i x))) =
        ∑ x, p x * (m (v x) * g (v x, a i x))

/-- Section 1, Step 4. Apply this to the merged singleton law and the
product of the two clipped weights. Only pairwise independence is used. -/
theorem centered_arm_energy {V A : Type*} (p F : X → ℝ) (v : X → V)
    (a : I → X → A) (μ : V → ℝ) (q : I → V × A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hind : IndependentArms p v a) (hv : IsMean p F v μ)
    (hq : ∀ i, IsMean p F (fun x => (v x, a i x)) (q i))
    (K : ℝ) (hK : ∀ x, F x ^ 2 ≤ K ^ 4) :
    (∑ i, ∑ x, p x * (q i (v x, a i x) - μ (v x)) ^ 2) ≤ K ^ 4 := by
  let d := fun i (y : V × A) => q i y - μ y.1
  let b := fun i x => d i (v x, a i x)
  have center (i : I) (m : V → ℝ) :
      (∑ x, p x * (b i x * m (v x))) = 0 := by
    have h := (hq i (fun y => m y.1)).symm.trans (hv m)
    simp only [b, d, sub_mul, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have orth (i j : I) (hne : i ≠ j) :
      (∑ x, p x * (b i x * b j x)) = 0 := by
    obtain ⟨m, hm⟩ := hind j i (Ne.symm hne) (d i)
    refine (hm (d j)).trans ?_
    simpa only [b, mul_comm] using center j m
  have proj (i : I) :
      (∑ x, p x * (F x * b i x)) = ∑ x, p x * b i x ^ 2 := by
    refine (hq i (d i)).trans ?_
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (center i μ)
    apply Finset.sum_congr rfl
    intro x _
    simp only [b, d]
    ring
  refine (bessel p F b hp orth proj).trans ?_
  calc
    _ ≤ ∑ x, p x * K ^ 4 := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hK x) (hp x)
    _ = K ^ 4 := by rw [← Finset.sum_mul, h1, one_mul]
end UniversalClique.ArmEnergy
