module

public import UniversalClique.FiniteSwap

/-!
# Conditional probabilities of finite outputs

The kernel evaluates the conditional probability of each output atom
at the observation made on a given input. It has unit total mass on
positive inputs, even when the observation alphabet is infinite.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω A H : Type*} [Fintype Ω]

def atom (x : Ω → A) (a : A) (z : Ω) : ℝ := if x z = a then 1 else 0

def kernel (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (z : Ω) (a : A) : ℝ :=
  pred p (atom x a) h z

omit [Fintype Ω] in
theorem atom_bounds (x : Ω → A) (a : A) (z : Ω) :
    0 ≤ atom x a z ∧ atom x a z ≤ 1 := by
  unfold atom
  split <;> simp

theorem kernel_bound (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (hp : ∀ z, 0 ≤ p z)
    (z : Ω) (a : A) : 0 ≤ kernel p x h z a ∧ kernel p x h z a ≤ 1 :=
  pred_bounds p (atom x a) h hp (atom_bounds x a) z

theorem kernel_sum [Fintype A] (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (hp : ∀ z, 0 ≤ p z)
    (z : Ω) (hz : 0 < p z) : ∑ a, kernel p x h z a = 1 := by
  unfold kernel pred Pool.mean
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_eq_iff (marginal_pos hp hz h).ne', one_mul]
  unfold marginal
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases he : h w = h z <;> simp [he, atom, mul_ite]

end UniversalClique.FiniteScore
