module

public import UniversalClique.ScoreLength

/-!
# Simultaneous stabilization on a finite interval

A bounded family of increasing energies has a common step with small
increments. One can prescribe the upper endpoint of each candidate
interval as an arbitrary function of its lower endpoint. This permits
allocating a fresh block of roles after fixing the observations at
the lower endpoint.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

/-- The number of steps is uniform in the individual energy sequences. -/
theorem stable_depth (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ (I : Type) (S : Finset I) (E : I → ℕ → ℝ),
      S.card ≤ N → (∀ i ∈ S, ∀ d, 0 ≤ E i d ∧ E i d ≤ 1) →
      (∀ i ∈ S, ∀ d, E i d ≤ E i (d+1)) →
      ∃ d : Fin D, ∀ i ∈ S, Real.sqrt (E i (d.val+1) - E i d.val) ≤ ε := by
  obtain ⟨D,hD⟩ := exists_nat_gt ((N : ℝ) / ε^2)
  have hd : 0 < D := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hD)
  refine ⟨D,hd,?_⟩
  intro I S E hS hE hmono
  by_contra! h
  have ht (d : ℕ) (hd' : d ∈ range D) :
      ε^2 ≤ ∑ i ∈ S, (E i (d+1) - E i d) := by
    obtain ⟨i,hi,hg⟩ := h ⟨d,mem_range.mp hd'⟩
    have he : ε ≤ Real.sqrt (E i (d+1) - E i d) := hg.le
    have hs := pow_le_pow_left₀ hε.le he 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (hmono i hi d))] at hs
    exact hs.trans (single_le_sum (f := fun j => E j (d+1) - E j d)
      (fun j hj => sub_nonneg.mpr (hmono j hj d)) hi)
  apply ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hD).not_ge
  calc
    (D : ℝ) * ε^2 = ∑ _ ∈ range D, ε^2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ d ∈ range D, ∑ i ∈ S, (E i (d+1) - E i d) := sum_le_sum ht
    _ = ∑ i ∈ S, (E i D - E i 0) := by rw [sum_comm]; simp only [sum_range_sub]
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun i hi =>
      (sub_le_self _ (hE i hi 0).1).trans (hE i hi D).2
    _ ≤ N := by simpa using (Nat.cast_le.mpr hS : (S.card : ℝ) ≤ N)

/-- Select a common interval by first applying the one-step result
to the subsequence of iterated endpoints. -/
theorem stable_jump (N : ℕ) (ε : ℝ) (hε : 0 < ε) (next : ℕ → ℕ) (h : ∀ d, d < next d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (I : Type) (S : Finset I) (E : I → ℕ → ℝ),
      S.card ≤ N → (∀ i ∈ S, ∀ d, 0 ≤ E i d ∧ E i d ≤ 1) →
      (∀ i ∈ S, Monotone (E i)) →
      ∃ d : ℕ, next d ≤ D ∧ ∀ i ∈ S, Real.sqrt (E i (next d) - E i d) ≤ ε := by
  let a : ℕ → ℕ := Nat.rec 0 (fun _ b => next b)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun j => h (a j)
  obtain ⟨M,hM,H⟩ := stable_depth N ε hε
  refine ⟨a M,ha hM,?_⟩
  intro I S E hS hE he
  obtain ⟨j,hj⟩ := H I S (fun i j => E i (a j)) hS (fun i hi j => hE i hi (a j))
    (fun i hi j => he i hi (h (a j)).le)
  exact ⟨a j.val,ha.monotone (Nat.succ_le_of_lt j.isLt),hj⟩

end UniversalClique.FiniteScore
