module

public import UniversalClique.Comparison
public import UniversalClique.Pinsker

/-!
# Clipping the two likelihoods at a tested pair

Equation (4) of the two-branch proof. The event can be any subset of the
joint alphabet, including an error event that uses the pair-only label.
The site weights use the full increments before averaging out history labels.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

open scoped Classical

noncomputable section

variable {Ω W V A W' V' A' : Type*} [Fintype Ω] [Fintype W] [Fintype W']
  {q p : Ω → ℝ} {i : Endpoint Ω W V A} {j : Endpoint Ω W' V' A'}

theorem SeparateFillings.symm (h : SeparateFillings i j p) : SeparateFillings j i p := by
  intro f g
  simpa only [mul_comm] using h g f

namespace Endpoint

variable (i)

theorem fillAvg_one (hp : ∀ x, 0 ≤ p x) {x : Ω} (hx : 0 < p x) :
    i.fillAvg p (fun _ => 1) x = 1 := by
  unfold fillAvg
  simp only [mul_one]
  have h : (∑ w, if (i.vertex w, i.arm w) = i.va x then marginal p i.observe w else 0)
      = marginal p i.va (i.va x) :=
    marginal_comp p i.observe (fun w => (i.vertex w, i.arm w)) (i.va x)
  rw [h, div_self (marginal_pos hp hx i.va).ne']

/-- The one-site comparison keeps the original arm given the vertex. -/
def single (q p : Ω → ℝ) (w : W) : ℝ :=
  marginal p i.observe w * i.update q p w

theorem single_sum [Fintype V] (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1)
    (hfill : SeparateFillings i j p) :
    ∑ w, i.single q p w = 1 := by
  unfold single
  rw [marginal_sum]
  have hf := hfill (i.update q p) (fun _ => 1)
  simp only [mul_one] at hf
  rw [hf]
  refine Eq.trans ?_ ((i.mean_vertexRatio hq hp hdom).trans hq1)
  apply Finset.sum_congr rfl
  intro x _
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [j.fillAvg_one hp hx, mul_one, i.fillAvg_update hq hp hdom hx]

omit [Fintype W] in
theorem single_pos (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (w : W) (hw : 0 < marginal q i.observe w) :
    0 < i.single q p w := by
  obtain ⟨x, hx, hobs⟩ : ∃ x, 0 < q x ∧ i.observe x = w := by
    by_contra! h
    have hz : marginal q i.observe w = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split
      next e => exact le_antisymm (le_of_not_gt fun hpos => h x hpos e) (hq x)
      next => rfl
    exact hw.ne' hz
  subst w
  have hpx := hdom x hx
  obtain ⟨hs, ha⟩ := i.ratios_pos hq hp hx hpx
  unfold single
  rw [i.update_eq_weight hq p hx]
  exact mul_pos (marginal_pos hp hpx _) (div_pos hs ha)

/-- The divergence to the one-site comparison is precisely the arm cost. -/
theorem single_kl [Fintype V] [Fintype A] (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x) :
    kl (marginal q i.observe) (i.single q p) = i.armCost q p := by
  rw [i.armCost_eq hq]
  unfold kl
  rw [marginal_sum q i.observe (fun w => Real.log (marginal q i.observe w / i.single q p w))]
  apply Finset.sum_congr rfl
  intro x _
  rcases (hq x).eq_or_lt with hx | hx
  · simp [← hx]
  obtain ⟨hsi, _⟩ := i.ratios_pos hq hp hx (hdom x hx)
  unfold single
  rw [i.update_eq_weight hq p hx, div_mul_eq_div_div]
  change q x * Real.log (i.siteRatio q p x / (i.siteRatio q p x / i.armRatio q p x)) =
    q x * Real.log (i.armRatio q p x)
  rw [div_div_cancel₀ hsi.ne']

def discrepancy (q p : Ω → ℝ) (x : Ω) : ℝ :=
  |i.siteRatio q p x - i.update q p (i.observe x)|

theorem discrepancy_bound [Fintype V] [Fintype A] (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (hq1 : ∑ x, q x = 1) (hfill : SeparateFillings i j p) :
    ∑ x, p x * i.discrepancy q p x ≤ Real.sqrt (2 * i.armCost q p) := by
  have hs : ∑ w, marginal q i.observe w = 1 := by
    simpa only [mul_one, hq1] using marginal_sum q i.observe (fun _ => 1)
  have hb := pinsker (marginal_nonneg hq i.observe)
    (fun w => mul_nonneg (marginal_nonneg hp i.observe w) (i.update_nonneg hq hp w))
    (i.single_pos hq hp hdom) hs (i.single_sum hq hp hdom hq1 hfill)
  rw [← i.single_kl hq hp hdom]
  refine le_trans (le_of_eq ?_) hb
  let g : W → ℝ := fun w => |marginal q i.observe w / marginal p i.observe w - i.update q p w|
  change (∑ x, p x * g (i.observe x)) = _
  rw [← marginal_sum p i.observe g]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [g]
  conv_lhs => lhs; rw [← abs_of_nonneg (marginal_nonneg hp i.observe w)]
  rw [← abs_mul, mul_sub]
  by_cases h : marginal p i.observe w = 0
  · simp [h, marginal_zero_of_zero hq hp hdom i.observe w h]
  · rw [mul_div_cancel₀ _ h]

end Endpoint

/-- Clipping two nonnegative factors only costs their two L¹ errors,
each multiplied by the clipping threshold. -/
theorem clip_product {a b c d K : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min K a * min K b ≤ c*d + K*(|a-c| + |b-d|) := by
  have ha' : min K a - min K c ≤ |a - c| := by
    apply (le_abs_self _).trans
    simpa using abs_min_sub_min_le_max K a K c
  have hb' : min K b - min K d ≤ |b - d| := by
    apply (le_abs_self _).trans
    simpa using abs_min_sub_min_le_max K b K d
  have h₁ := (mul_le_mul_of_nonneg_right ha' (le_min hK hb)).trans
    (mul_le_mul_of_nonneg_left (min_le_left K b) (abs_nonneg _))
  have h₂ := (mul_le_mul_of_nonneg_left hb' (le_min hK hc)).trans
    (mul_le_mul_of_nonneg_right (min_le_left K c) (abs_nonneg _))
  have h₃ := mul_le_mul (min_le_right K c) (min_le_right K d) (le_min hK hd) hc
  linarith only [h₁, h₂, h₃]

/-- Equation (4), before integrating away the labels to the history. -/
theorem clipping_bound [Fintype V] [Fintype V'] [Fintype A] [Fintype A']
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (hq1 : ∑ x, q x = 1) (hind : IndependentVertices i j p)
    (hfill : SeparateFillings i j p) (B : Finset Ω) {K : ℝ} (hK : 0 ≤ K) :
    ∑ x ∈ B, p x * (min K (i.siteRatio q p x) * min K (j.siteRatio q p x)) ≤
      ∑ x ∈ B, q x + Real.sqrt (kl q (comparison i j q p) / 2) +
        K * (Real.sqrt (2*i.armCost q p) + Real.sqrt (2*j.armCost q p)) := by
  have hB := pinsker_event hq (comparison_nonneg i j hq hp)
    (comparison_pos i j hq hp hdom) hq1 (comparison_sum i j hq hp hdom hq1 hind hfill) B
  have hi := i.discrepancy_bound hq hp hdom hq1 hfill
  have hj := j.discrepancy_bound hq hp hdom hq1 hfill.symm
  refine le_trans ?_ (add_le_add hB (mul_le_mul_of_nonneg_left (add_le_add hi hj) hK))
  have hδ : ∀ x, 0 ≤ p x * i.discrepancy q p x + p x * j.discrepancy q p x :=
    fun x => add_nonneg (mul_nonneg (hp x) (abs_nonneg _)) (mul_nonneg (hp x) (abs_nonneg _))
  rw [← Finset.sum_add_distrib]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg (s := B) hδ) hK))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h := clip_product (a := i.siteRatio q p x) (b := j.siteRatio q p x) hK
    (div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hp _ _))
    (i.update_nonneg hq hp (i.observe x)) (j.update_nonneg hq hp (j.observe x))
  refine le_trans (mul_le_mul_of_nonneg_left h (hp x)) (le_of_eq ?_)
  unfold comparison Endpoint.discrepancy
  ring

end

end UniversalClique.RelativeEntropy
