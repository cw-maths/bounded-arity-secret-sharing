module

public import UniversalClique.Comparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# KL packing from a bound on products of tests

Section 1, Steps 1 and 4. A normalized product inequality of exponent L
gives a sum of projected divergences bounded by L times the joint one.
Choosing L = 1 covers independent columns. Choosing L = 2 gives (1)
once the product inequality is proved for the reference law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [Fintype A] {q p : Ω → ℝ}

/-- Normalized tests of the observations have joint product mean at
most one. The test at each site has its own moment normalization. -/
def ProductBound (p : Ω → ℝ) (obs : I → Ω → A) (L : ℝ) : Prop :=
  ∀ g : I → A → ℝ, (∀ i a, 0 ≤ g i a) →
    (∀ i, ∑ x, p x * (g i (obs i x)) ^ L = 1) → ∑ x, p x * ∏ i, g i (obs i x) ≤ 1

/-- One direction of the variational principle, allowing a nonnegative
test that vanishes outside the support of q. -/
theorem log_test_le_kl (g : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1)
    (hgn : ∀ x, 0 ≤ g x) (hg : ∀ x, 0 < q x → 0 < g x)
    (hmean : ∑ x, p x * g x ≤ 1) :
    ∑ x, q x * Real.log (g x) ≤ kl q p := by
  have h : (∑ x, q x * Real.log (g x)) ≤
      ∑ x, (q x * Real.log (q x / p x) + p x * g x - q x) := by
    apply Finset.sum_le_sum
    intro x _
    rcases (hq x).eq_or_lt with hx | hx
    · simpa only [← hx, zero_mul, zero_add, sub_zero] using mul_nonneg (hp x) (hgn x)
    have hpx := hdom x hx
    have hgx := hg x hx
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hpx hgx) hx)) hx.le
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', Real.log_div (mul_pos hpx hgx).ne' hx.ne',
      Real.log_mul hpx.ne' hgx.ne'] at he
    rw [Real.log_div hx.ne' hpx.ne']
    linarith only [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq1] at h
  unfold kl
  linarith only [h, hmean]

/-- Take a fractional power of each marginal likelihood. Atoms on which
both marginal laws vanish have no effect on any integral. -/
theorem kl_packing (obs : I → Ω → A) {L : ℝ} (hL : 0 < L)
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1)
    (hprod : ProductBound p obs L) :
    (∑ i, kl (marginal q (obs i)) (marginal p (obs i))) ≤ L * kl q p := by
  let r := fun i a => marginal q (obs i) a / marginal p (obs i) a
  let g := fun i a => (r i a) ^ L⁻¹
  have hr (i : I) (a : A) : 0 ≤ r i a :=
    div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hp _ _)
  have hrp (i : I) (x : Ω) (hx : 0 < q x) : 0 < r i (obs i x) :=
    div_pos (marginal_pos hq hx _) (marginal_pos hp (hdom x hx) _)
  have hg (i : I) (a : A) : 0 ≤ g i a := Real.rpow_nonneg (hr i a) _
  have hgp (i : I) (x : Ω) (hx : 0 < q x) : 0 < g i (obs i x) :=
    Real.rpow_pos_of_pos (hrp i x hx) _
  have htest (i : I) : ∑ x, p x * (g i (obs i x)) ^ L = 1 := by
    simp only [g, Real.rpow_inv_rpow (hr i _) hL.ne']
    rw [← marginal_sum p (obs i) (r i)]
    have hm : ∑ a, marginal q (obs i) a = 1 := by
      simpa only [mul_one, hq1] using marginal_sum q (obs i) (fun _ => 1)
    refine Eq.trans ?_ hm
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : marginal p (obs i) a = 0
    · rw [hz, zero_mul, marginal_zero_of_zero hq hp hdom _ _ hz]
    · exact mul_div_cancel₀ _ hz
  have htotal := log_test_le_kl (fun x => ∏ i, g i (obs i x)) hq hp hdom hq1
    (fun x => Finset.prod_nonneg fun i _ => hg i _)
    (fun x hx => Finset.prod_pos fun i _ => hgp i x hx) (hprod g hg htest)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left htotal hL.le)
  have hi (i : I) : kl (marginal q (obs i)) (marginal p (obs i)) =
      ∑ x, q x * Real.log (r i (obs i x)) :=
    marginal_sum q (obs i) (fun a => Real.log (r i a))
  simp only [hi]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rcases (hq x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [Real.log_prod (fun i _ => (hgp i x hx).ne'), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [g]
  rw [Real.log_rpow (hrp i x hx), mul_left_comm L, mul_inv_cancel_left₀ hL.ne']

omit [Fintype A] in
/-- Product means factor exactly under independent observations. -/
theorem productBound_one (obs : I → Ω → A)
    (hind : ∀ g : I → A → ℝ, (∑ x, p x * ∏ i, g i (obs i x)) =
      ∏ i, ∑ x, p x * g i (obs i x)) : ProductBound p obs 1 := by
  intro g _ hg
  simp only [Real.rpow_one] at hg
  simp [hind g, hg]

end UniversalClique.RelativeEntropy

end
