module

public import UniversalClique.Retained
public import UniversalClique.MergeUpper

/-!
# Projecting clipped weights and measuring privacy

Construct the observed tilt by averaging the clipped full likelihood under
the reference law. It stays in [0,K], and the retained mass is exactly the
pushforward of the clipped full law. The privacy input can then be given
as mean total variation before clipping.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open RelativeEntropy Overlap MergeUpper

variable {J A B I X V L Z D E : Type} [Fintype D]

namespace Raw

/-- The same observed tilt works for every choice of the other test site.
The branch law itself may depend on the secret and history. -/
def branch (r : Raw J A I X D) (K : ℝ) (hist : J → A → ℝ)
    (update : J → I → A → X → ℝ) : Branch J A I X where
  hist := hist
  update := update
  tilt j i a := Pool.mean (r.p j i a) (fun d => min K (r.q j i a d / r.p j i a d))
    (r.obs j i a)

variable {r : Raw J A I X D} {K : ℝ} {hist : J → A → ℝ}
    {update : J → I → A → X → ℝ}

private theorem clip_range (hq : ∀ j i a d, 0 ≤ r.q j i a d)
    (hp : ∀ j i a d, 0 ≤ r.p j i a d) (hK : 0 ≤ K)
    (j : J) (i : I) (a : A) (x : X) :
    0 ≤ marginal (r.clip K j i a) (r.obs j i a) x ∧
    marginal (r.clip K j i a) (r.obs j i a) x ≤ marginal (r.p j i a) (r.obs j i a) x * K := by
  constructor
  · apply Finset.sum_nonneg
    intro d _
    split
    · exact mul_nonneg (hp j i a d) (le_min hK (div_nonneg (hq j i a d) (hp j i a d)))
    · exact le_rfl
  · unfold marginal
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d _
    split
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hp j i a d)
    · rw [zero_mul]

theorem branch_tilt_bound (hq : ∀ j i a d, 0 ≤ r.q j i a d)
    (hp : ∀ j i a d, 0 ≤ r.p j i a d) (hK : 0 ≤ K)
    (j : J) (i : I) (a : A) (x : X) :
    0 ≤ (r.branch K hist update).tilt j i a x ∧
      (r.branch K hist update).tilt j i a x ≤ K := by
  have h := clip_range hq hp hK j i a x
  have hx : 0 ≤ marginal (r.p j i a) (r.obs j i a) x := by
    apply Finset.sum_nonneg
    intro d _
    split
    · exact hp j i a d
    · exact le_rfl
  refine ⟨div_nonneg h.1 hx, ?_⟩
  change marginal (r.clip K j i a) (r.obs j i a) x /
    marginal (r.p j i a) (r.obs j i a) x ≤ K
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    exact hK
  · exact (div_le_iff₀ hx).mpr (h.2.trans_eq (mul_comm _ _))

/-- For the projected branch the retained-mass identity follows from
the likelihood formula, including on null observations. -/
theorem branch_valid {base : J → I → X → ℝ}
    (hq : ∀ j i a d, 0 ≤ r.q j i a d) (hp : ∀ j i a d, 0 ≤ r.p j i a d)
    (hd : ∀ j i a d, 0 < r.q j i a d → 0 < r.p j i a d)
    (hq1 : ∀ j i a, ∑ d, r.q j i a d = 1) (hp1 : ∀ j i a, ∑ d, r.p j i a d = 1)
    (hu : ∀ j i a x, base j i x * update j i a x = marginal (r.p j i a) (r.obs j i a) x)
    (hK : 0 ≤ K) : r.Valid (r.branch K hist update) base K := by
  refine ⟨hq, hp, hd, hq1, hp1, hu, ?_⟩
  intro j i a x
  by_cases hz : marginal (r.p j i a) (r.obs j i a) x = 0
  · have h := clip_range hq hp hK j i a x
    rw [hz, zero_mul] at h
    rw [hz, zero_mul, le_antisymm h.2 h.1]
  · exact mul_div_cancel₀ _ hz

theorem full_sum [Fintype X] [Fintype A] {b : Branch J A I X} {base : J → I → X → ℝ}
    (h : r.Valid b base K) (h1 : ∀ j, ∑ a, b.hist j a = 1) (j : J) (i : I) :
    ∑ x, r.full b j i x = 1 := by
  have hs (a : A) : (∑ x, marginal (r.q j i a) (r.obs j i a) x) = 1 := by
    simpa only [mul_one, h.q_sum] using marginal_sum (r.q j i a) (r.obs j i a) (fun _ => 1)
  unfold full
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hs, mul_one, h1]

end Raw

variable [Fintype X]

theorem common_eq_one_sub_tv (q p : X → ℝ) (hq : ∑ x, q x = 1) (hp : ∑ x, p x = 1) :
    common q p = 1 - tv q p := by
  have hs : (∑ x, 2 * min (q x) (p x)) = ∑ x, (q x + p x - |q x - p x|) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases le_total (q x) (p x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hq, hp] at hs
  unfold common tv
  linarith only [hs]

namespace Experiment

variable [Fintype J] [Fintype A] [Fintype B] [Fintype I] [Fintype E] [Fintype Z]
    {m : Experiment J A B I X V L Z} {K C₀ C₁ ε : ℝ}
    {r : Raw J A I X D} {s : Raw J B I X E}

theorem privacy_of_tv (v : m.Valid K)
    (hr : r.Valid m.first m.base K) (hs : s.Valid m.second m.base K)
    (hpriv : (∑ j, m.w j * ∑ i, tv (r.full m.first j i) (s.full m.second j i)) ≤
      (Fintype.card I : ℝ) * ε) : m.Privacy r s ε := by
  have he (j : J) (i : I) : common (r.full m.first j i) (s.full m.second j i) =
      1 - tv (r.full m.first j i) (s.full m.second j i) :=
    common_eq_one_sub_tv _ _ (Raw.full_sum hr v.sum₀ j i) (Raw.full_sum hs v.sum₁ j i)
  unfold Privacy
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, mul_sub, ← Finset.sum_mul, v.w_sum, one_mul]
  linarith only [hpriv]

/-- Direct input to the lower estimate from the TV and KL budgets. -/
theorem retained_overlap_tv (v : m.Valid K) (hK : 1 < K)
    (hr : r.Valid m.first m.base K) (hs : s.Valid m.second m.base K)
    (hpriv : (∑ j, m.w j * ∑ i, tv (r.full m.first j i) (s.full m.second j i)) ≤
      (Fintype.card I : ℝ) * ε)
    (h₀ : r.cost m.first m.w ≤ (Fintype.card I : ℝ) * C₀)
    (h₁ : s.cost m.second m.w ≤ (Fintype.card I : ℝ) * C₁) :
    (Fintype.card I : ℝ) * (1 - ε - (C₀ + C₁ + 2) / Real.log K) ≤
      ∑ j, m.w j * ∑ i, m.overlap j i :=
  retained_overlap v hK hr hs (privacy_of_tv v hr hs hpriv) h₀ h₁

end Experiment
end UniversalClique.Merge
