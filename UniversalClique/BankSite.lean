module

public import UniversalClique.BankCoupling

/-!
# Singleton laws after adding the external banks

Integrating the two banks leaves the law of the core unchanged. This
preserves normalization and the conditional independence of the arms
toward other tested sites.
-/

@[expose] public section

namespace UniversalClique.BankCoupling

variable {Y V U W I L : Type} [Fintype Y] [Fintype U] [Fintype W]

/-- The marginal on the core is exactly the original mass. -/
theorem core_marginal (p : Y → ℝ) (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (sF : ∀ t, ∑ x, F t x = 1) (sD : ∀ t, ∑ x, D t x = 1) (f : Y → ℝ) :
    (∑ x, site p v F D x * f x.1) = ∑ y, p y * f y := by
  rw [integrate p v F D (fun x => f x.1), average_core v F D sF sD f]

theorem site_sum (p : Y → ℝ) (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (hp : ∑ y, p y = 1) (sF : ∀ t, ∑ x, F t x = 1) (sD : ∀ t, ∑ x, D t x = 1) :
    ∑ x, site p v F D x = 1 := by
  simpa only [mul_one, hp] using core_marginal p v F D sF sD (fun _ => 1)

/-- The arm tests in the pool depend only on the core. The same conditional
means therefore witness independence after adding the two banks. -/
theorem arms {p : Y → ℝ} {v : Y → V} {a : I → Y → L}
    (h : ArmEnergy.IndependentArms p v a) (F : V → U → ℝ) (D : V → W → ℝ)
    (sF : ∀ t, ∑ x, F t x = 1) (sD : ∀ t, ∑ x, D t x = 1) :
    ArmEnergy.IndependentArms (site p v F D) (fun x => v x.1) (fun i x => a i x.1) := by
  intro i j hij f
  obtain ⟨m, hm⟩ := h i j hij f
  refine ⟨m, fun g => ?_⟩
  rw [core_marginal p v F D sF sD (fun y => f (v y, a j y) * g (v y, a i y)),
      core_marginal p v F D sF sD (fun y => m (v y) * g (v y, a i y))]
  exact hm g

end UniversalClique.BankCoupling
