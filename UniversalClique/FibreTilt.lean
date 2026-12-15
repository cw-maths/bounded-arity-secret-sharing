module

public import UniversalClique.FiniteScore

/-!
# Changing the law of a finite observation

The likelihood is constant on each fibre. Lifting the observed
distribution with that likelihood preserves every observation test
and costs exactly the divergence of the observed distributions.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω Y : Type} [Fintype Ω] (p ν : Ω → ℝ) (h : Ω → Y)

def ratio (z : Ω) : ℝ := marginal ν h (h z) / marginal p h (h z)

def tilt (z : Ω) : ℝ := p z * ratio p ν h z

variable (hp : ∀ z, 0 ≤ p z) (hν : ∀ z, 0 ≤ ν z) (hd : ∀ z, 0 < ν z → 0 < p z)

include hp hν hd

private theorem restore_ratio (y : Y) :
    marginal p h y * (marginal ν h y / marginal p h y) = marginal ν h y := by
  by_cases hz : marginal p h y = 0
  · rw [marginal_zero_of_zero hν hp hd h y hz, hz, zero_mul]
  · exact mul_div_cancel₀ _ hz

/-- Tilting by the observed likelihood reproduces every test of the
observation. The argument uses only the finite image of h. -/
theorem tilt_integral (g : Ω → ℝ) (hg : Reads h g) :
    (∑ z, tilt p ν h z * g z) = ∑ z, ν z * g z := by
  let e : Ω → Set.range h := Set.rangeFactorization h
  let u := fun y : Set.range h => g y.property.choose
  have hu (z : Ω) : u (e z) = g z := hg _ _ (e z).property.choose_spec
  have hm (r : Ω → ℝ) (y : Set.range h) : marginal r e y = marginal r h (y : Y) := by
    unfold marginal
    refine sum_congr rfl fun z _ => ?_
    have iff : e z = y ↔ h z = (y : Y) := Subtype.ext_iff
    simp only [iff]
  let w := fun y : Set.range h => marginal ν h y / marginal p h y
  have he (z : Ω) : w (e z) = ratio p ν h z := rfl
  have hl := marginal_sum p e (fun y => w y * u y)
  have hr := marginal_sum ν e u
  simp only [hu, he, hm, ← mul_assoc] at hl hr
  refine hl.symm.trans (Eq.trans ?_ hr)
  exact sum_congr rfl fun y _ =>
    congrArg (· * u y) (restore_ratio p ν h hp hν hd (y : Y))

variable [Fintype Y]

/-- The expected log likelihood on the lifted space is the observed KL. -/
theorem ratio_cost :
    (∑ z, p z * ratio p ν h z * Real.log (ratio p ν h z)) =
      kl (marginal ν h) (marginal p h) := by
  have hg : Reads h (fun z => Real.log (ratio p ν h z)) := by
    intro z w hz
    simp only [ratio, hz]
  exact (tilt_integral p ν h hp hν hd _ hg).trans
    (marginal_sum ν h (fun y => Real.log (marginal ν h y / marginal p h y))).symm

/-- The full tilted law costs exactly the observed divergence. -/
theorem tilt_cost : kl (tilt p ν h) p = kl (marginal ν h) (marginal p h) := by
  rw [← ratio_cost p ν h hp hν hd]
  unfold kl tilt
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  · rw [mul_div_cancel_left₀ _ hz]

end UniversalClique.FiniteScore
