module

public import UniversalClique.ClippingLoss
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Clipping a native likelihood and a message likelihood

The message factor has bounded KL under the native law. First cap
that factor, then choose the native cap using the first cap as a
multiplier. Increasing both caps to their maximum can only decrease
the loss on the true factors. Only then approximate the native factor
in the original reference law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

private theorem cap_size (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧ (C + 1) / Real.log K ≤ ε := by
  let K := Real.exp ((C + 1) / ε)
  have hk : 1 < K := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨K,hk,(div_le_iff₀ (Real.log_pos hk)).mpr ?_⟩
  rw [show Real.log K = _ from Real.log_exp _,mul_div_cancel₀ _ hε.ne']

private theorem cap_tail {Ω : Type} [Fintype Ω] (p w : Ω → ℝ)
    (C K : ℝ) (hp : ∀ z, 0 ≤ p z) (hw : ∀ z, 0 ≤ w z)
    (hp1 : ∑ z, p z = 1) (hw1 : ∑ z, p z * w z = 1) (hK : 1 < K)
    (hkl : kl (fun z => p z * w z) p ≤ C) :
    (∑ z, p z * (w z - min K (w z))) ≤ (C + 1) / Real.log K := by
  have hd (z) (hz : 0 < p z * w z) : 0 < p z :=
    pos_of_mul_pos_left hz (hw z)
  have ht := clipping_loss (fun z => mul_nonneg (hp z) (hw z)) hp hd hw1 hp1 hK
  refine le_trans (le_of_eq ?_) (ht.trans (div_le_div_of_nonneg_right
    (add_le_add_left hkl 1) (Real.log_pos hK).le))
  simp only [mul_sub,sum_sub_distrib,hw1]
  refine congrArg (1 - ·) (sum_congr rfl fun z _ => ?_)
  by_cases hz : p z = 0
  · simp [hz]
  rw [mul_div_cancel_left₀ _ hz]

private theorem cap_point (L R f K D : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hd : D ≤ K) :
    |L * R - min K (max 0 f) * min K R| ≤
      L * (R - min D R) + D * (L - min K L) + K * |L - f| := by
  have hK := hD.trans hd
  have htrue : min K L * min K R ≤ L * R :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hK hR) hL
  have hup : min K L * min D R ≤ min K L * min K R :=
    mul_le_mul_of_nonneg_left (min_le_min_right R hd) (le_min hK hL)
  have hcost := mul_le_mul_of_nonneg_right (min_le_left D R)
    (sub_nonneg.mpr (min_le_right K L))
  have hdist : |min K L - min K (max 0 f)| ≤ |L - f| := by
    refine le_trans (b := |L - max 0 f|) ?_ ?_
    · simpa using abs_min_sub_min_le_max K L K (max 0 f)
    simpa [max_eq_right hL] using abs_max_sub_max_le_max (0 : ℝ) L 0 f
  refine (abs_sub_le _ (min K L * min K R) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr htrue)]
    linarith only [hup,hcost]
  rw [← sub_mul,abs_mul,abs_of_nonneg (le_min hK hR),mul_comm]
  exact mul_le_mul (min_le_left _ _) hdist (abs_nonneg _) hK

/-- A common cap and a tolerance for the native predictor suffice
uniformly over the alphabet and all three normalized laws. -/
theorem double_clip (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ K δ : ℝ, 1 < K ∧ 0 < δ ∧ ∀ (Ω : Type) [Fintype Ω] (p L R f : Ω → ℝ),
      let a := fun z => p z * L z
      let q := fun z => a z * R z
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ z, 0 ≤ L z) → (∀ z, 0 ≤ R z) →
      (∑ z, a z = 1) → (∑ z, q z = 1) → kl a p ≤ C → kl q a ≤ C →
      (∑ z, p z * |L z - f z|) ≤ δ →
      (∑ z, |q z - p z * (min K (max 0 (f z)) * min K (R z))|) ≤ ε := by
  obtain ⟨D,hD,hR'⟩ := cap_size C (ε/3) hc (by positivity)
  have hd := zero_lt_one.trans hD
  obtain ⟨U,hU,hL'⟩ := cap_size C ((ε/3)/D) hc (by positivity)
  let K := max D U
  have hdk : D ≤ K := le_max_left _ _
  have hk := hd.trans_le hdk
  have hK := hD.trans_le hdk
  refine ⟨K,(ε/3)/K,hK,by positivity,?_⟩
  intro Ω _ p L R f a q hp hp1 hL hR ha1 hq1 hkl hkr hf
  have ht := (cap_tail a R C D (fun z => mul_nonneg (hp z) (hL z))
    hR ha1 hq1 hD hkr).trans hR'
  have hn := (cap_tail p L C K hp hL hp1 ha1 hK hkl).trans
    ((div_le_div_of_nonneg_left (by positivity : 0 ≤ C+1) (Real.log_pos hU)
      (Real.log_le_log (zero_lt_one.trans hU) (le_max_right _ _))).trans hL')
  have hn' := (le_div_iff₀ hd).mp hn
  have hf' := (le_div_iff₀ hk).mp hf
  refine le_trans (b := (∑ z, a z * (R z - min D (R z))) +
    (∑ z, p z * (L z - min K (L z))) * D + (∑ z, p z * |L z - f z|) * K) ?_
    ((add_le_add (add_le_add ht hn') hf').trans_eq (by ring))
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  dsimp only [q,a]
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (hp z)]
  refine (mul_le_mul_of_nonneg_left (cap_point _ _ (f z) _ _ (hL z) (hR z)
    hd.le hdk) (hp z)).trans_eq ?_
  ring

end UniversalClique.FiniteScore
