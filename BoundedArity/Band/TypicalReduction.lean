module

public import BoundedArity.Band.Profile
public import BoundedArity.Band.Relaxation
public import BoundedArity.Band.TypicalPopulation
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The counting reduction for a uniformly random access structure

The external counting statement and the deterministic band estimate are
explicit hypotheses of the asymptotic theorems in this module. For even sizes
the selected closed interval has width two, and for odd sizes it has width
three. Its bounds for small sizes do not affect the asymptotic premise.
-/

@[expose] public section

namespace BoundedArity.Band

open Filter
open scoped Topology

def typicalLower (n : ℕ) : ℕ := n / 2 - 1
def typicalWidth (n : ℕ) : ℕ := 2 + n % 2
def typicalUpper (n : ℕ) : ℕ := typicalLower n + typicalWidth n

/-- The central-band concentration input for the uniform labeled population. -/
def KorshunovInput : Prop :=
  Tendsto (fun n => populationFraction n (fun Γ =>
    OnBand Γ (typicalLower n) (typicalUpper n))) atTop (𝓝 1)

/-- The deterministic implication needed at a fixed arity `r`. -/
def DeterministicBandInput (r : ℕ) : Prop :=
  ∀ n (Γ : AccessStructure (Fin n)) lo hi, OnBand Γ lo hi →
    finiteRelaxationValue r Γ ≤ (ceiling r (hi - lo) : ℝ)

/-- A property containing an event of asymptotic fraction one also has
asymptotic fraction one. Both fractions use the same labeled population. -/
theorem populationFraction_tendsto_one_of_implication
    {Q R : (n : ℕ) → AccessStructure (Fin n) → Prop}
    (hQ : Tendsto (fun n => populationFraction n (Q n)) atTop (𝓝 1))
    (h : ∀ n Γ, Q n Γ → R n Γ) :
    Tendsto (fun n => populationFraction n (R n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hQ
    (tendsto_const_nhds (x := (1 : ℝ)))
  · exact fun n => populationFraction_mono (h n)
  · exact fun n => populationFraction_le_one (R n)

/-- The parity-dependent ceiling has exponent two at even sizes and three at
odd sizes. The counting and deterministic estimates enter independently. -/
theorem typical_ceiling_of_inputs (r : ℕ) (hK : KorshunovInput)
    (hdet : DeterministicBandInput r) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling r (typicalWidth n) : ℝ))) atTop (𝓝 1) := by
  apply populationFraction_tendsto_one_of_implication hK
  intro n Γ hΓ
  simpa [typicalUpper] using hdet n Γ (typicalLower n) (typicalUpper n) hΓ

/-- A single arity-dependent constant covers both parities. -/
theorem typical_uniform_ceiling_of_inputs (r : ℕ) (hK : KorshunovInput)
    (hdet : DeterministicBandInput r) :
    Tendsto (fun n => populationFraction n (fun Γ =>
      finiteRelaxationValue r Γ ≤ (ceiling r 3 : ℝ))) atTop (𝓝 1) := by
  apply populationFraction_tendsto_one_of_implication (typical_ceiling_of_inputs r hK hdet)
  intro n Γ hΓ
  have hw : typicalWidth n ≤ 3 := by unfold typicalWidth; omega
  have hc : ceiling r (typicalWidth n) ≤ ceiling r 3 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos (unionBudget r)) hw)) _
  exact hΓ.trans (Nat.cast_le.mpr hc)

end BoundedArity.Band
