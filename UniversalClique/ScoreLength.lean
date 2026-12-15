module

public import UniversalClique.Packing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Choosing the observation depth and packing size

Any finite collection of increasing energies in the unit interval has
one common step with small increments. The required depth depends
only on the number of energies. A separate cubic packing then makes
any fixed positive score gap incompatible with a quadratic budget.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

/-- Telescoping the sum of the energies bounds the number of steps
at which any one of them can change substantially. -/
theorem length (N : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (I : Type) (S : Finset I) (E : I → ℕ → ℝ),
      S.card = N → (∀ i ∈ S, ∀ d, 0 ≤ E i d ∧ E i d ≤ 1) →
      (∀ i ∈ S, ∀ d, E i d ≤ E i (d+1)) →
      ∃ d : Fin D, ∀ i ∈ S, (N : ℝ) * 2^N * Real.sqrt (E i (d.val+1) - E i d.val) ≤ 1 := by
  let K := (N : ℝ) * 2^N
  obtain ⟨D,hD⟩ := exists_nat_gt ((N : ℝ) * K^2)
  have hd : 0 < D := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hD)
  refine ⟨D,hd,?_⟩
  intro I S E hS hE hmono
  by_contra! h
  have ht (d : ℕ) (hd' : d ∈ range D) :
      1 ≤ ∑ i ∈ S, K^2 * (E i (d+1) - E i d) := by
    obtain ⟨i,hi,hg⟩ := h ⟨d,mem_range.mp hd'⟩
    have hlarge : 1 ≤ K * Real.sqrt (E i (d+1) - E i d) := hg.le
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlarge 2
    rw [one_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hmono i hi d))] at hs
    exact hs.trans (single_le_sum
      (f := fun j => K^2 * (E j (d+1) - E j d))
      (fun j hj => mul_nonneg (sq_nonneg K) (sub_nonneg.mpr (hmono j hj d))) hi)
  apply hD.not_ge
  calc
    (D : ℝ) = ∑ _ ∈ range D, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ range D, ∑ i ∈ S, K^2 * (E i (d+1) - E i d) := sum_le_sum ht
    _ = ∑ i ∈ S, K^2 * (E i D - E i 0) := by
      rw [sum_comm]
      simp only [← mul_sum, sum_range_sub]
    _ ≤ ∑ _ ∈ S, K^2 := by
      refine sum_le_sum fun i hi => mul_le_of_le_one_right (sq_nonneg K) ?_
      exact (sub_le_self _ (hE i hi 0).1).trans (hE i hi D).2
    _ = (N : ℝ) * K^2 := by rw [sum_const, hS, nsmul_eq_mul]

/-- Choose a small positive coefficient first. The resulting positive
gain per block makes a cubic packing exceed the quadratic budget even
with one extra nat of slack. -/
theorem choose_packing (t : ℕ) (ht : 3 ≤ t) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (n : ℕ) (S : Finset (Finset (Fin n))) (c : ℝ),
      Packing.IsPacking t S ∧ 0 < c ∧ c ≤ 1/2 ∧
      C * (n : ℝ)^2 + 1 < (S.card : ℝ) * (c*δ - 2*c^2) := by
  let c := min (δ/4) (1/2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hg : 0 < c*δ - 2*c^2 := by
    have h : c ≤ δ/4 := min_le_left _ _
    have hgap : 0 < δ - 2*c := by linarith only [hδ,h]
    linarith only [mul_pos hc hgap]
  let k := t * (1 + t + t^2)
  obtain ⟨m,hm⟩ := exists_nat_gt ((C * (k : ℝ)^2 + 1) / (c*δ - 2*c^2))
  have hpos : 0 < m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hm)
  have hone : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hstep := (div_lt_iff₀ hg).mp hm
  obtain ⟨S,hS,hcard⟩ := Packing.exists_cubic_packing ht m
  refine ⟨k*m,S,c,hS,hc,min_le_right _ _,?_⟩
  rw [hcard, Nat.cast_pow, Nat.cast_mul]
  calc
    C * ((k : ℝ) * m)^2 + 1 ≤ (C * (k : ℝ)^2 + 1) * (m : ℝ)^2 := by
      rw [mul_pow, add_mul, one_mul, mul_assoc]
      exact add_le_add le_rfl (one_le_pow₀ hone)
    _ < ((m : ℝ) * (c*δ - 2*c^2)) * (m : ℝ)^2 :=
      mul_lt_mul_of_pos_right hstep (by positivity)
    _ = _ := by ring

end UniversalClique.FiniteScore
