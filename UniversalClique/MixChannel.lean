module

public import UniversalClique.FiniteChannel
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Mixing finite channels with a common choice of component

The input alphabet and the channel may vary with the component.
Retaining the component index gives exactly the weighted sum of
divergences. Sending this tagged input through the channel and
forgetting the index can only decrease the divergence.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {J Y : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)]
  (r : J → ℝ) (K : ∀ j, A j → Y → ℝ) (q p : ∀ j, A j → ℝ)

def mix (y : Y) : ℝ := ∑ j, r j * push (K j) (q j) y

private def input (z : Σ j, A j) : ℝ := r z.1 * q z.1 z.2

private def channel (z : Σ j, A j) : Y → ℝ := K z.1 z.2

private theorem mix_eq : mix r K q = push (channel K) (input r q) := by
  funext y
  simp only [mix, push, Fintype.sum_sigma, channel, input, mul_sum, mul_assoc]

omit [Fintype J] [∀ j, Fintype (A j)] in
private theorem input_dom (hr : ∀ j, 0 ≤ r j) (hq : ∀ j a, 0 ≤ q j a)
    (hd : ∀ j a, 0 < q j a → 0 < p j a)
    (z : Σ j, A j) (hz : 0 < input r q z) : 0 < input r p z :=
  mul_pos (pos_of_mul_pos_left hz (hq _ _)) (hd _ _ (pos_of_mul_pos_right hz (hr _)))

variable [Fintype Y]

theorem mix_dom (hr : ∀ j, 0 ≤ r j) (hk : ∀ j a y, 0 ≤ K j a y)
    (hq : ∀ j a, 0 ≤ q j a) (hp : ∀ j a, 0 ≤ p j a)
    (hd : ∀ j a, 0 < q j a → 0 < p j a) :
    ∀ y, 0 < mix r K q y → 0 < mix r K p y := by
  rw [mix_eq, mix_eq]
  exact push_dom _ _ _ (fun _ _ => hk _ _ _) (fun _ => mul_nonneg (hr _) (hq _ _))
    (fun _ => mul_nonneg (hr _) (hp _ _)) (input_dom r q p hr hq hd)

theorem mix_kl (hr : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1)
    (hk : ∀ j a y, 0 ≤ K j a y) (hk1 : ∀ j a, ∑ y, K j a y = 1)
    (hq : ∀ j a, 0 ≤ q j a) (hp : ∀ j a, 0 ≤ p j a)
    (hd : ∀ j a, 0 < q j a → 0 < p j a) (hq1 : ∀ j, ∑ a, q j a = 1) :
    kl (mix r K q) (mix r K p) ≤ ∑ j, r j * kl (q j) (p j) := by
  have hs : ∑ z, input r q z = 1 := by
    simp only [Fintype.sum_sigma, input, ← mul_sum, hq1, mul_one, hr1]
  rw [mix_eq, mix_eq]
  refine (push_kl (channel K) (input r q) (input r p) (fun z => hk z.1 z.2) (fun z => hk1 z.1 z.2)
    (fun _ => mul_nonneg (hr _) (hq _ _)) (fun _ => mul_nonneg (hr _) (hp _ _))
    (input_dom r q p hr hq hd) hs).trans_eq ?_
  unfold kl input
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r j = 0
  · simp [h]
  simp only [mul_div_mul_left _ _ h, mul_sum, mul_assoc]

end UniversalClique.FiniteScore
