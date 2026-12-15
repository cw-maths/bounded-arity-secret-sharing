module

public import UniversalClique.FiniteScore
public import UniversalClique.ClippingLoss

/-!
# Predicting a likelihood from visible scores

Truncate a likelihood at K and scale it to the unit interval. Under its
tilt the gain from subtracting a predictor controls the variance left
unexplained under the reference. Rescaling the predictor estimates the
original likelihood, with a tail error controlled by relative entropy.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {Ω Y : Type*}

def clip (K : ℝ) (ℓ : Ω → ℝ) (z : Ω) : ℝ := min 1 (ℓ z / K)

theorem clip_bounds (K : ℝ) (ℓ : Ω → ℝ) (hK : 1 ≤ K) (hℓ : ∀ z, 0 ≤ ℓ z) (z : Ω) :
    0 ≤ clip K ℓ z ∧ clip K ℓ z ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (hℓ z) (zero_le_one.trans hK)), min_le_left _ _⟩

theorem scaled_clip (K : ℝ) (ℓ : Ω → ℝ) (hK : 0 < K) (z : Ω) :
    K * clip K ℓ z = min K (ℓ z) := by
  unfold clip
  rw [mul_min_of_nonneg _ _ hK.le, mul_one, mul_div_cancel₀ _ hK.ne']

private theorem point_gain (K : ℝ) (ℓ : Ω → ℝ) (hK : 0 < K) (z : Ω)
    (y : ℝ) (hy : y ≤ 1) :
    K * ((clip K ℓ z - y)^2 + (clip K ℓ z - y) * y) ≤ ℓ z * (clip K ℓ z - y) := by
  rw [show K * ((clip K ℓ z - y)^2 + (clip K ℓ z - y) * y) =
    K * clip K ℓ z * (clip K ℓ z - y) by ring, scaled_clip K ℓ hK]
  rcases le_total (ℓ z) K with h|h
  · rw [min_eq_right h]
  have he : clip K ℓ z = 1 := min_eq_left ((one_le_div hK).mpr h)
  rw [he]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hy)

variable [Fintype Ω] (p q ℓ : Ω → ℝ) (h : Ω → Y) (K : ℝ)

/-- Only the joint law of the score and the observation needs to have
the stated likelihood. The tilted law may differ elsewhere. -/
theorem scaled_gain (hp : ∀ z, 0 ≤ p z) (hℓ : ∀ z, 0 ≤ ℓ z) (hK : 1 ≤ K)
    (hproj : ∀ f : ℝ → Y → ℝ,
      (∑ z, q z * f (ℓ z) (h z)) = ∑ z, p z * (ℓ z * f (ℓ z) (h z))) :
    K * (∑ z, p z * (clip K ℓ z - pred p (clip K ℓ) h z)^2) ≤
      ∑ z, q z * (clip K ℓ z - pred p (clip K ℓ) h z) := by
  let X := clip K ℓ
  let M := pred p X h
  have hm := orthogonal p X h M hp (reads_pred p X h)
  have ht : (∑ z, q z * (X z - M z)) = ∑ z, p z * (ℓ z * (X z - M z)) :=
    hproj (fun x y => min 1 (x / K) - Pool.mean p X h y)
  have he := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (point_gain K ℓ (zero_lt_one.trans_le hK) z (M z)
      (pred_bounds p X h hp (clip_bounds K ℓ hK hℓ) z).2) (hp z)
  change K * (∑ z, p z * (X z - M z)^2) ≤ ∑ z, q z * (X z - M z)
  rw [ht]
  change (∑ z, p z * ((clip K ℓ z - M z) * M z)) = 0 at hm
  simpa only [mul_left_comm (p _) K, ← mul_sum, mul_add, sum_add_distrib, hm, add_zero, mul_zero]
    using he

theorem gain (hp : ∀ z, 0 ≤ p z) (hℓ : ∀ z, 0 ≤ ℓ z) (hK : 1 ≤ K)
    (hproj : ∀ f : ℝ → Y → ℝ,
      (∑ z, q z * f (ℓ z) (h z)) = ∑ z, p z * (ℓ z * f (ℓ z) (h z))) :
    (∑ z, p z * (clip K ℓ z - pred p (clip K ℓ) h z)^2) ≤
      ∑ z, q z * (clip K ℓ z - pred p (clip K ℓ) h z) :=
  (le_mul_of_one_le_left (sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) hK).trans
    (scaled_gain p q ℓ h K hp hℓ hK hproj)

/-- The clipped likelihood misses at most this much reference mass. -/
theorem clipped_tail (D : ℝ) (hp : ∀ z, 0 ≤ p z) (hℓ : ∀ z, 0 ≤ ℓ z)
    (hp1 : ∑ z, p z = 1) (hℓ1 : ∑ z, p z * ℓ z = 1) (hK : 1 < K)
    (hD : ∑ z, p z * ℓ z * Real.log (ℓ z) ≤ D) :
    (∑ z, p z * (ℓ z - K * clip K ℓ z)) ≤ (D + 1) / Real.log K := by
  have hratio (z) (hz : p z ≠ 0) : p z * ℓ z / p z = ℓ z := mul_div_cancel_left₀ _ hz
  have hd (z) (hz : 0 < p z * ℓ z) : 0 < p z := by
    exact (hp z).lt_of_ne fun he => hz.ne' (by rw [← he, zero_mul])
  have ht := clipping_loss (fun z => mul_nonneg (hp z) (hℓ z)) hp hd hℓ1 hp1 hK
  have hkl : kl (fun z => p z * ℓ z) p ≤ D := by
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) hD
    by_cases hz : p z = 0
    · simp [hz]
    rw [hratio z hz]
  refine le_trans (le_of_eq ?_) (ht.trans (div_le_div_of_nonneg_right
    (add_le_add_left hkl 1) (Real.log_pos hK).le))
  simp only [mul_sub, sum_sub_distrib, hℓ1, scaled_clip K ℓ (zero_lt_one.trans hK)]
  refine congrArg (1 - ·) (sum_congr rfl fun z _ => ?_)
  by_cases hz : p z = 0
  · simp [hz]
  rw [hratio z hz]

/-- Convert a second moment bound on the clipped residual to an
absolute error bound on the full likelihood. -/
theorem recover (D : ℝ) (hp : ∀ z, 0 ≤ p z) (hℓ : ∀ z, 0 ≤ ℓ z)
    (hp1 : ∑ z, p z = 1) (hℓ1 : ∑ z, p z * ℓ z = 1) (hK : 1 < K)
    (hD : ∑ z, p z * ℓ z * Real.log (ℓ z) ≤ D) :
    (∑ z, p z * |ℓ z - K * pred p (clip K ℓ) h z|) ≤ (D + 1) / Real.log K +
      K * Real.sqrt (∑ z, p z * (clip K ℓ z - pred p (clip K ℓ) h z)^2) := by
  have hk := zero_lt_one.trans hK
  let M := pred p (clip K ℓ) h
  have hdist : (∑ z, p z * |clip K ℓ z - M z|) ≤
      Real.sqrt (∑ z, p z * (clip K ℓ z - M z)^2) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [sq_abs] using Overlap.square_mean_le p (fun z => |clip K ℓ z - M z|) hp hp1
  refine le_trans ?_ (add_le_add (clipped_tail p ℓ K D hp hℓ hp1 hℓ1 hK hD)
    (mul_le_mul_of_nonneg_left hdist hk.le))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm K (p z), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  have htail : 0 ≤ ℓ z - K * clip K ℓ z := by
    rw [scaled_clip K ℓ hk]
    exact sub_nonneg.mpr (min_le_right _ _)
  have ha := abs_add_le (ℓ z - K * clip K ℓ z) (K * (clip K ℓ z - M z))
  rw [abs_of_nonneg htail, abs_mul, abs_of_pos hk] at ha
  exact (congrArg abs (show ℓ z - K * M z =
    ℓ z - K * clip K ℓ z + K * (clip K ℓ z - M z) by ring)).trans_le ha

end UniversalClique.FiniteScore
