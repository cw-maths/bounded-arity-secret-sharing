module

public import UniversalClique.RelativeEntropy

/-!
# Normalizing the comparison law in equation (2)

Take the two structural hypotheses in their test-function form. The
reference vertices are independent, and, given the vertices and arms,
the two endpoint records are filled separately from their own conditional
laws. The arms themselves may be correlated.

We construct the comparison mass by multiplying by vertex and filling
density changes. At null branch vertex-arm inputs we leave the filling
unchanged. We check normalization and the support and factorization needed
by the relative entropy identity. The derivation of the two structural
hypotheses after revealing a history belongs to a different step.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

open scoped Classical

noncomputable section

variable {Ω W V A W' V' A' : Type*} [Fintype Ω]

theorem marginal_nonneg {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (f : Ω → W) (w : W) :
    0 ≤ marginal q f w := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact hq x
  · exact le_rfl

/-- Absolute continuity is preserved by deterministic observations. -/
theorem marginal_zero_of_zero {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (f : Ω → W) (w : W) (h : marginal p f w = 0) : marginal q f w = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  split
  next hfx =>
    rw [← hfx] at h
    rcases (hq x).eq_or_lt with hx | hx
    · exact hx.symm
    · exact ((marginal_pos hp (hdom x hx) f).ne' h).elim
  next => rfl

theorem marginal_comp [Fintype W] [DecidableEq V] (p : Ω → ℝ) (f : Ω → W) (g : W → V) (v : V) :
    (∑ w, if g w = v then marginal p f w else 0) = marginal p (g ∘ f) v := by
  have h := marginal_sum p f (fun w => if g w = v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hv : g (f x) = v <;> simp [hv]

namespace Endpoint

variable (i : Endpoint Ω W V A)

/-- Likelihood ratio for the vertex alone. -/
def vertexRatio (q p : Ω → ℝ) (v : V) : ℝ :=
  marginal q (i.vertex ∘ i.observe) v / marginal p (i.vertex ∘ i.observe) v

/-- Vertex and filling likelihood changes. The quotient of site and
vertex-arm likelihoods is the likelihood for the remaining record. -/
def update (q p : Ω → ℝ) (w : W) : ℝ :=
  let z := (i.vertex w, i.arm w)
  i.vertexRatio q p z.1 *
    if marginal q i.va z = 0 then 1
    else (marginal q i.observe w / marginal p i.observe w) /
      (marginal q i.va z / marginal p i.va z)

theorem update_nonneg {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (w : W) :
    0 ≤ i.update q p w := by
  apply mul_nonneg (div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hp _ _))
  split
  · exact zero_le_one
  · exact div_nonneg (div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hp _ _))
      (div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hp _ _))

theorem update_eq_weight {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (p : Ω → ℝ)
    {x : Ω} (hx : 0 < q x) : i.update q p (i.observe x) = i.weight q p x := by
  have hva := (marginal_pos hq hx i.va).ne'
  unfold update weight armRatio siteRatio cond vertexRatio
  dsimp only [va] at hva ⊢
  rw [ite_eq_right hva]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Each new vertex mass is its old mass times its vertex likelihood. -/
theorem mean_vertexRatio [Fintype V] {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x) :
    (∑ x, p x * i.vertexRatio q p (i.vertex (i.observe x))) = ∑ x, q x := by
  let f := i.vertex ∘ i.observe
  change (∑ x, p x * i.vertexRatio q p (f x)) = ∑ x, q x
  rw [← marginal_sum p f (i.vertexRatio q p)]
  calc
    _ = ∑ v, marginal q f v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : marginal p f v = 0
      · rw [h, zero_mul, marginal_zero_of_zero hq hp hdom f v h]
      · exact mul_div_cancel₀ _ h
    _ = _ := by simpa using marginal_sum q f (fun _ => 1)

/-- Expectation under the reference conditional law of an endpoint given
its vertex and arm. Only used at positive reference inputs. -/
def fillAvg [Fintype W] (p : Ω → ℝ) (g : W → ℝ) (x : Ω) : ℝ :=
  (∑ w, if (i.vertex w, i.arm w) = i.va x then marginal p i.observe w * g w else 0) /
    marginal p i.va (i.va x)

/-- Averaging the update over a conditional filling cancels exactly the
filling change, including when the branch never sees this vertex-arm pair. -/
theorem fillAvg_update [Fintype W] {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x) {x : Ω} (hx : 0 < p x) :
    i.fillAvg p (i.update q p) x = i.vertexRatio q p (i.vertex (i.observe x)) := by
  let z := i.va x
  let g : W → V × A := fun w => (i.vertex w, i.arm w)
  let c := i.vertexRatio q p z.1
  have hpz : marginal p i.va z ≠ 0 := (marginal_pos hp hx i.va).ne'
  change (∑ w, if g w = z then marginal p i.observe w * i.update q p w else 0) /
    marginal p i.va z = c
  by_cases hz : marginal q i.va z = 0
  · have hs : (∑ w, if g w = z then marginal p i.observe w * i.update q p w else 0)
        = c * (∑ w, if g w = z then marginal p i.observe w else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : g w = z
      · rw [ite_eq_left hw, ite_eq_left hw, mul_comm]
        have hupdate : i.update q p w = c := by
          unfold update
          dsimp only
          change (i.vertex w, i.arm w) = z at hw
          rw [hw, ite_eq_left hz, mul_one]
          rw [show i.vertex w = z.1 from congrArg Prod.fst hw]
        rw [hupdate]
      · simp only [ite_eq_right hw, mul_zero]
    have hm : (∑ w, if g w = z then marginal p i.observe w else 0) = marginal p i.va z :=
      marginal_comp p i.observe g z
    rw [hs, hm, mul_div_cancel_right₀ _ hpz]
  · have hs : (∑ w, if g w = z then marginal p i.observe w * i.update q p w else 0)
        = c / (marginal q i.va z / marginal p i.va z) *
          (∑ w, if g w = z then marginal q i.observe w else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : g w = z
      · rw [ite_eq_left hw, ite_eq_left hw]
        have hupdate : i.update q p w =
            c * ((marginal q i.observe w / marginal p i.observe w) /
              (marginal q i.va z / marginal p i.va z)) := by
          unfold update
          dsimp only
          change (i.vertex w, i.arm w) = z at hw
          rw [hw, ite_eq_right hz]
          rw [show i.vertex w = z.1 from congrArg Prod.fst hw]
        rw [hupdate]
        by_cases hw0 : marginal p i.observe w = 0
        · rw [hw0, zero_mul, marginal_zero_of_zero hq hp hdom i.observe w hw0, mul_zero]
        · rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel₀ _ hw0, ← mul_div_assoc,
            div_mul_eq_mul_div]
      · simp only [ite_eq_right hw, mul_zero]
    have hm : (∑ w, if g w = z then marginal q i.observe w else 0) = marginal q i.va z :=
      marginal_comp q i.observe g z
    rw [hs, hm]
    change c / (marginal q i.va z / marginal p i.va z) * marginal q i.va z /
      marginal p i.va z = c
    rw [mul_div_assoc, div_mul_cancel₀ _ (div_ne_zero hz hpz)]

end Endpoint

variable (i : Endpoint Ω W V A) (j : Endpoint Ω W' V' A')

/-- Independence of the two vertex projections, tested against products. -/
def IndependentVertices (p : Ω → ℝ) : Prop :=
  ∀ (f : V → ℝ) (g : V' → ℝ),
    (∑ x, p x * (f (i.vertex (i.observe x)) * g (j.vertex (j.observe x)))) =
    (∑ x, p x * f (i.vertex (i.observe x))) * (∑ x, p x * g (j.vertex (j.observe x)))

/-- The test-function identity obtained by drawing the two vertex-arm
pairs from their joint law and filling each increment separately. -/
def SeparateFillings [Fintype W] [Fintype W'] (p : Ω → ℝ) : Prop :=
  ∀ (f : W → ℝ) (g : W' → ℝ),
    (∑ x, p x * (f (i.observe x) * g (j.observe x))) =
    (∑ x, p x * (i.fillAvg p f x * j.fillAvg p g x))

/-- Reweight the reference by the two vertex and filling changes. -/
def comparison (q p : Ω → ℝ) (x : Ω) : ℝ :=
  p x * (i.update q p (i.observe x) * j.update q p (j.observe x))

variable {q p : Ω → ℝ}

theorem comparison_nonneg (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (x : Ω) :
    0 ≤ comparison i j q p x :=
  mul_nonneg (hp x) (mul_nonneg (i.update_nonneg hq hp _) (j.update_nonneg hq hp _))

theorem comparison_factor (hq : ∀ x, 0 ≤ q x) (p : Ω → ℝ) (x : Ω) (hx : 0 < q x) :
    comparison i j q p x = p x * (i.weight q p x * j.weight q p x) := by
  unfold comparison
  rw [i.update_eq_weight hq p hx, j.update_eq_weight hq p hx]

/-- The comparison gives positive mass to every positive branch atom. -/
theorem comparison_pos (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (x : Ω) (hx : 0 < q x) :
    0 < comparison i j q p x := by
  have hpx := hdom x hx
  obtain ⟨hsi, hai⟩ := i.ratios_pos hq hp hx hpx
  obtain ⟨hsj, haj⟩ := j.ratios_pos hq hp hx hpx
  rw [comparison_factor i j hq p x hx]
  exact mul_pos hpx (mul_pos (div_pos hsi hai) (div_pos hsj haj))

/-- The explicit comparison law has mass one. The two reference hypotheses
are only needed for normalization, not for the additive divergence identity. -/
theorem comparison_sum [Fintype W] [Fintype W'] [Fintype V] [Fintype V']
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (hq1 : ∑ x, q x = 1) (hind : IndependentVertices i j p)
    (hfill : SeparateFillings i j p) :
    ∑ x, comparison i j q p x = 1 := by
  unfold comparison
  rw [hfill (i.update q p) (j.update q p)]
  calc
    _ = ∑ x, p x * (i.vertexRatio q p (i.vertex (i.observe x)) *
          j.vertexRatio q p (j.vertex (j.observe x))) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases (hp x).eq_or_lt with hx | hx
      · simp [← hx]
      rw [i.fillAvg_update hq hp hdom hx, j.fillAvg_update hq hp hdom hx]
    _ = 1 := by
      rw [hind (i.vertexRatio q p) (j.vertexRatio q p), i.mean_vertexRatio hq hp hdom,
        j.mean_vertexRatio hq hp hdom, hq1, one_mul]

/-- Equation (2) with the explicit reweighted law and no likelihood
factorization hypothesis. Combine with `comparison_sum` for probability laws. -/
theorem comparison_identity [Fintype W] [Fintype V] [Fintype A]
    [Fintype W'] [Fintype V'] [Fintype A'] (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x) :
    kl q (comparison i j q p) = kl q p -
      kl (marginal q i.observe) (marginal p i.observe) -
      kl (marginal q j.observe) (marginal p j.observe) +
      i.armCost q p + j.armCost q p :=
  pair_identity i j hq hp hdom (comparison_factor i j hq p)

end

end UniversalClique.RelativeEntropy
