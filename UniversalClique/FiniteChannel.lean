module

public import UniversalClique.KLPacking

/-!
# Relative entropy after a common finite channel

Attach the channel output to both input laws. On the support of the
first law the channel factor cancels from their likelihood ratio.
Forgetting the input can therefore only decrease the divergence.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {A B : Type} [Fintype A] (K : A → B → ℝ) (q p : A → ℝ)

def push (b : B) : ℝ := ∑ a, p a * K a b

theorem push_nn (hk : ∀ a b, 0 ≤ K a b) (hq : ∀ a, 0 ≤ q a) (b : B) :
    0 ≤ push K q b :=
  sum_nonneg fun a _ => mul_nonneg (hq a) (hk a b)

omit [Fintype A] in
private theorem channel_dom (hk : ∀ a b, 0 ≤ K a b) (hq : ∀ a, 0 ≤ q a)
    (hd : ∀ a, 0 < q a → 0 < p a) (z : A × B)
    (hz : 0 < q z.1 * K z.1 z.2) : 0 < p z.1 * K z.1 z.2 :=
  mul_pos (hd _ (pos_of_mul_pos_left hz (hk _ _))) (pos_of_mul_pos_right hz (hq _))

variable [Fintype B]

theorem push_test (g : B → ℝ) :
    (∑ b, push K q b * g b) = ∑ a, q a * ∑ b, K a b * g b := by
  simp only [push, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem push_sum (hk1 : ∀ a, ∑ b, K a b = 1) (hq1 : ∑ a, q a = 1) :
    ∑ b, push K q b = 1 := by
  simpa only [mul_one, hk1, hq1] using push_test K q (fun _ => 1)

private theorem output (p : A → ℝ) :
    marginal (fun z : A × B => p z.1 * K z.1 z.2) Prod.snd = push K p := by
  funext b
  classical
  simp [marginal, Fintype.sum_prod_type, push]

theorem push_dom (hk : ∀ a b, 0 ≤ K a b) (hq : ∀ a, 0 ≤ q a)
    (hp : ∀ a, 0 ≤ p a) (hd : ∀ a, 0 < q a → 0 < p a) (b : B)
    (hb : 0 < push K q b) : 0 < push K p b := by
  refine (push_nn K p hk hp b).lt_of_ne fun h => hb.ne' ?_
  rw [← output] at h ⊢
  exact marginal_zero_of_zero (fun _ => mul_nonneg (hq _) (hk _ _))
    (fun _ => mul_nonneg (hp _) (hk _ _)) (channel_dom K q p hk hq hd) _ _ h.symm

theorem push_kl (hk : ∀ a b, 0 ≤ K a b) (hk1 : ∀ a, ∑ b, K a b = 1)
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (hd : ∀ a, 0 < q a → 0 < p a)
    (hq1 : ∑ a, q a = 1) :
    kl (push K q) (push K p) ≤ kl q p := by
  let Q := fun z : A × B => q z.1 * K z.1 z.2
  let P := fun z : A × B => p z.1 * K z.1 z.2
  have hQ : ∀ z, 0 ≤ Q z := fun _ => mul_nonneg (hq _) (hk _ _)
  have hP : ∀ z, 0 ≤ P z := fun _ => mul_nonneg (hp _) (hk _ _)
  have hs : ∑ z, Q z = 1 := by
    simp only [Q, Fintype.sum_prod_type, ← mul_sum, hk1, mul_one, hq1]
  have hc : kl Q P = kl q p := by
    unfold kl Q P
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    calc
      _ = ∑ b, q a * K a b * Real.log (q a / p a) := by
        refine sum_congr rfl fun b _ => ?_
        by_cases h : K a b = 0
        · simp [h]
        rw [mul_div_mul_right _ _ h]
      _ = _ := by rw [← sum_mul, ← mul_sum, hk1, mul_one]
  have h := kl_packing (fun _ : Unit => (Prod.snd : A × B → B)) (L := 1) zero_lt_one
    hQ hP (channel_dom K q p hk hq hd) hs (productBound_one _ (fun _ => by simp))
  simpa only [Fintype.sum_unique, one_mul, hc, show marginal Q Prod.snd = _ from output K q,
    show marginal P Prod.snd = _ from output K p] using h

end UniversalClique.FiniteScore
