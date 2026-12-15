module

public import UniversalClique.ClippingLoss
public import UniversalClique.MergeUpper

/-!
# Changing an approximate reference law

Let q have bounded divergence from p. Replace p by a nearby reference
r, and restrict q to the atoms where p is at most twice r. The clipping
estimate bounds the discarded mass uniformly over finite alphabets.
After normalization the new law has bounded divergence from r. This
avoids any continuity assumption on relative entropy.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

open Finset MergeUpper

variable {X : Type*} [Fintype X]

/-- Restrict the original branch to the part of its support where the
two references have the required pointwise comparison. -/
def keep (q p r : X → ℝ) (x : X) : ℝ := if p x ≤ 2 * r x then q x else 0

variable {q p r : X → ℝ}

omit [Fintype X] in
private theorem keep_bounds (hq : ∀ x, 0 ≤ q x) (p r : X → ℝ) (x : X) :
    0 ≤ keep q p r x ∧ keep q p r x ≤ q x := by
  unfold keep
  split <;> simp [hq x]

/-- Quantitative estimate before choosing a clipping level. On the
discarded atoms the old reference mass is at most twice the absolute
difference between the two reference masses. -/
theorem keep_loss (r : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    {K : ℝ} (hK : 1 < K) :
    1 - ∑ x, keep q p r x ≤ (kl q p + 1) / Real.log K + 4 * K * tv p r := by
  have h (x : X) : p x * min K (q x / p x) ≤ keep q p r x + 2 * K * |p x - r x| := by
    unfold keep
    split
    · exact (retained_le (hq x) (hp x)).trans (le_add_of_nonneg_right (by positivity))
    next hx =>
      have h' : p x ≤ 2 * |p x - r x| := by linarith only [hx, le_abs_self (p x - r x)]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (hp x)).trans ?_
      rw [zero_add]
      linarith only [mul_le_mul_of_nonneg_right h' (zero_lt_one.trans hK).le]
  have hs := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, ← mul_sum] at hs
  unfold tv
  linarith only [hs, clipping_loss hq hp hdom hq1 hp1 hK]

omit [Fintype X] in
private theorem kl_atom_keep (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (r : X → ℝ) {Z : ℝ} (hZ : 1/2 ≤ Z) (x : X) :
    keep q p r x * Real.log ((keep q p r x / Z) / r x) ≤
      q x * Real.log (q x / p x) + p x + 2 * keep q p r x := by
  unfold keep
  split
  next h =>
    rcases (hq x).eq_or_lt with hx | hx
    · simp [← hx, hp x]
    have hp' := hdom x hx
    have hr' : 0 < r x := by linarith only [hp',h]
    have hz : 0 < Z := by linarith only [hZ]
    have hz' : p x ≤ 2 * 2 * (Z * r x) := by
      linarith only [h, mul_le_mul_of_nonneg_right hZ hr'.le]
    have hratio : (q x / Z) / r x ≤ (q x / p x) * (2 * 2) := by
      rw [div_div, div_le_iff₀ (mul_pos hz hr')]
      calc
        q x = q x / p x * p x := (div_mul_cancel₀ _ hp'.ne').symm
        _ ≤ q x / p x * (2 * 2 * (Z * r x)) :=
          mul_le_mul_of_nonneg_left hz' (div_pos hx hp').le
        _ = _ := by ring
    have hlog := Real.log_le_log (div_pos (div_pos hx hz) hr') hratio
    rw [Real.log_mul (div_pos hx hp').ne' (by norm_num),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)] at hlog
    have ht : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hu : Real.log ((q x / Z) / r x) ≤ Real.log (q x / p x) + 2 := by
      linarith only [ht,hlog]
    linarith only [mul_le_mul_of_nonneg_left hu hx.le, hp x]
  · rw [zero_mul, mul_zero]
    linarith only [atom_log_lower (hq x) (hp x) (hdom x), hq x]

/-- A restriction of mass at least one half followed by normalization
costs at most a factor of two and an additive four nats. -/
theorem keep_normalize (r : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    (hZ : 1/2 ≤ ∑ x, keep q p r x) :
    let Z := ∑ x, keep q p r x
    let q' := fun x => keep q p r x / Z
    (∀ x, 0 ≤ q' x) ∧ (∑ x, q' x = 1) ∧ (∀ x, 0 < q' x → 0 < r x) ∧
      tv q' q ≤ 1 - Z ∧ kl q' r ≤ 2 * kl q p + 4 := by
  intro Z q'
  change 1/2 ≤ Z at hZ
  have hz : 0 < Z := by linarith only [hZ]
  have hz' : Z ≤ 1 := (sum_le_sum fun x _ => (keep_bounds hq p r x).2).trans_eq hq1
  have hnorm : ∑ x, q' x = 1 := by
    simp only [q', div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  refine ⟨fun x => div_nonneg (keep_bounds hq p r x).1 hz.le, hnorm, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : 0 < keep q p r x := (lt_div_iff₀ hz).mp hx |>.trans_eq' (zero_mul _)
    have hp' := hdom x (hx'.trans_le (keep_bounds hq p r x).2)
    unfold keep at hx'
    split at hx'
    · linarith
    · exact (lt_irrefl _ hx').elim
  · have ht (x : X) : |q' x - q x| ≤
        (q' x - keep q p r x) + (q x - keep q p r x) := by
      have hx := keep_bounds hq p r x
      have hl : keep q p r x ≤ q' x := by
        exact (le_div_iff₀ hz).mpr (mul_le_of_le_one_right hx.1 hz')
      rw [abs_le]
      constructor <;> linarith only [hx.2,hl]
    have hsum := sum_le_sum (s := univ) fun x _ => ht x
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hnorm, hq1] at hsum
    unfold tv Z
    linarith only [hsum]
  · have hsum := sum_le_sum (s := univ) fun x _ => kl_atom_keep hq hp hdom r hZ x
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hp1] at hsum
    have hbound : Z * kl q' r ≤ kl q p + 1 + 2 * Z := by
      unfold kl
      rw [mul_sum]
      simp only [q', ← mul_assoc, mul_div_cancel₀ _ hz.ne']
      exact hsum
    rw [← mul_le_mul_iff_right₀ hz]
    linarith only [hbound, hZ, mul_le_mul_of_nonneg_right hZ (kl_nonneg hq hp hdom hq1 hp1)]

/-- A uniform tolerance for changing the reference on any finite
alphabet. The tolerance may depend on the total divergence bound and
the required error, so the alphabet can be chosen afterwards. -/
theorem change_reference {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hhalf : δ ≤ 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Type) [Fintype X] (q p r : X → ℝ),
      (∀ x, 0 ≤ q x) → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ r x) →
      (∀ x, 0 < q x → 0 < p x) → (∑ x, q x = 1) → (∑ x, p x = 1) → (∑ x, r x = 1) →
      kl q p ≤ M → tv p r ≤ η →
      ∃ q' : X → ℝ, (∀ x, 0 ≤ q' x) ∧ (∑ x, q' x = 1) ∧ (∀ x, 0 < q' x → 0 < r x) ∧
        tv q' q ≤ δ ∧ kl q' r ≤ 2 * kl q p + 4 := by
  let K := Real.exp (2 * (M + 1) / δ)
  have hK : 1 < K := Real.one_lt_exp_iff.mpr (by positivity)
  have hk : 0 < K := zero_lt_one.trans hK
  refine ⟨(δ / 2) / (4 * K), by positivity, ?_⟩
  intro X inst q p r hq hp _ hd hq1 hp1 _ hkl htv
  have h₁ : (kl q p + 1) / Real.log K ≤ δ / 2 := by
    rw [div_le_iff₀ (Real.log_pos hK), show Real.log K = _ from Real.log_exp _]
    calc
      _ ≤ M + 1 := by linarith only [hkl]
      _ = _ := by field_simp
  have h₂ : 4 * K * tv p r ≤ δ / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * K)).mp htv
  have hz : 1 - ∑ x, keep q p r x ≤ δ := by
    linarith only [keep_loss r hq hp hd hq1 hp1 hK, h₁, h₂]
  obtain ⟨hn,hm,ha,ht,hc⟩ := keep_normalize r hq hp hd hq1 hp1 (by linarith only [hz,hhalf])
  exact ⟨_, hn, hm, ha, ht.trans hz, hc⟩

end UniversalClique.RelativeEntropy
