module

public import UniversalClique.StableDepth

/-!
# Two nested choices of observation depth

The first family has a fixed tolerance throughout a long interval.
The lower endpoint determines both the number of tests and the
tolerance for a second family. This second family needs only one
stable step inside the interval.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

/-- The bound on the required depth is uniform in both families of
energies. The choice of the second tolerance may depend arbitrarily
on the lower endpoint, even if these tolerances tend to zero. -/
theorem nested_depth (N : ℕ) (ε : ℝ) (hε : 0 < ε) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ d, 0 < δ d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (I : Type) (S : Finset I) (E : I → ℕ → ℝ)
      (F : ∀ d, Fin (M d) → ℕ → ℝ), S.card ≤ N →
      (∀ i ∈ S, ∀ d, 0 ≤ E i d ∧ E i d ≤ 1) → (∀ i ∈ S, Monotone (E i)) →
      (∀ d i k, 0 ≤ F d i k ∧ F d i k ≤ 1) → (∀ d i, Monotone (F d i)) →
      ∃ d k : ℕ, d ≤ k ∧ k < D ∧ (∀ i ∈ S, Real.sqrt (E i (k+1) - E i d) ≤ ε) ∧
        (∀ i, Real.sqrt (F d i (k+1) - F d i k) ≤ δ d) := by
  let L := fun d => (stable_depth (M d) (δ d) (hδ d)).choose
  have hL (d) := (stable_depth (M d) (δ d) (hδ d)).choose_spec
  let next := fun d => d + L d
  have hn (d) : d < next d := Nat.lt_add_of_pos_right (hL d).1
  obtain ⟨D,hD,H⟩ := stable_jump N ε hε next hn
  refine ⟨D,hD,?_⟩
  intro I S E F hS hE he hF hf
  obtain ⟨d,hd,hde⟩ := H I S E hS hE he
  obtain ⟨j,hj⟩ := (hL d).2 (Fin (M d)) univ (fun i k => F d i (d+k))
    (by simp) (fun i _ k => hF d i (d+k)) (fun i _ k => hf d i (Nat.le_succ (d+k)))
  have hk : d + j.val < next d := Nat.add_lt_add_left j.isLt d
  refine ⟨d,d+j.val,Nat.le_add_right _ _,hk.trans_le hd,?_,fun i => hj i (mem_univ i)⟩
  intro i hi
  exact (Real.sqrt_le_sqrt (sub_le_sub (he i hi (Nat.succ_le_of_lt hk)) le_rfl)).trans (hde i hi)

end UniversalClique.FiniteScore
