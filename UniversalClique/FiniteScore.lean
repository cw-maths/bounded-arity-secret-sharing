module

public import UniversalClique.Pool
public import UniversalClique.Comparison

/-!
# Prediction of a bounded score from finite observations

The sample space is finite, but its observed values can have any type.
The predictor is the mean on each observed fibre. Refining observations
increases its squared norm by the squared distance of the two predictors.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω Y Z : Type*} [Fintype Ω]

def pred (p X : Ω → ℝ) (h : Ω → Y) (z : Ω) : ℝ := Pool.mean p X h (h z)

def Reads (h : Ω → Y) (g : Ω → Z) : Prop := ∀ x y, h x = h y → g x = g y

def energy (p X : Ω → ℝ) (h : Ω → Y) : ℝ := ∑ z, p z * (pred p X h z) ^ 2

variable (p X : Ω → ℝ) (h : Ω → Y)

theorem reads_pred : Reads h (pred p X h) := by
  intro x y e
  exact congrArg (Pool.mean p X h) e

theorem pred_bounds (hp : ∀ z, 0 ≤ p z) (hX : ∀ z, 0 ≤ X z ∧ X z ≤ 1) (ω : Ω) :
    0 ≤ pred p X h ω ∧ pred p X h ω ≤ 1 := by
  have hn := marginal_nonneg hp h (h ω)
  have ha : marginal (fun z => p z * X z) h (h ω) ≤ marginal p h (h ω) := by
    apply sum_le_sum
    intro z _
    split
    · exact mul_le_of_le_one_right (hp z) (hX z).2
    · exact le_rfl
  refine ⟨div_nonneg (marginal_nonneg (fun z => mul_nonneg (hp z) (hX z).1) h (h ω)) hn, ?_⟩
  rcases hn.eq_or_lt with he | he
  · simp [pred, Pool.mean, ← he]
  · exact (div_le_iff₀ he).mpr (by simpa only [one_mul] using ha)

/-- Centering on the observed fibre kills every test read from that
observation, including when some fibres have zero total mass. -/
theorem orthogonal (g : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hg : Reads h g) :
    ∑ z, p z * ((X z - pred p X h z) * g z) = 0 := by
  let e : Ω → Set.range h := Set.rangeFactorization h
  let u : Set.range h → ℝ := fun b => g b.property.choose
  have hu (z : Ω) : u (e z) = g z := hg _ z (e z).property.choose_spec
  have hm (w : Ω → ℝ) (z : Ω) : marginal w e (e z) = marginal w h (h z) := by
    unfold marginal
    refine sum_congr rfl fun x _ => ?_
    have iff : e x = e z ↔ h x = h z := Subtype.ext_iff
    simp only [iff]
  have ha (z : Ω) : Pool.mean p X e (e z) = pred p X h z := by
    rw [pred, Pool.mean, Pool.mean, hm, hm]
  have := Pool.isMean hp X e u
  simp only [ha, hu] at this
  rw [show (∑ z, p z * ((X z - pred p X h z) * g z)) =
      (∑ z, p z * (X z * g z)) - ∑ z, p z * (pred p X h z * g z) by
      simp only [sub_mul, mul_sub, sum_sub_distrib]]
  exact sub_eq_zero.mpr this

/-- Pythagoras for nested observations. -/
theorem step (k : Ω → Z) (hp : ∀ z, 0 ≤ p z) (hk : Reads k h) :
    (∑ z, p z * (pred p X k z - pred p X h z) ^ 2) = energy p X k - energy p X h := by
  have he := orthogonal p X h (pred p X h) hp (reads_pred p X h)
  have hf := orthogonal p X k (pred p X h) hp
    (fun x y e => reads_pred p X h x y (hk x y e))
  unfold energy
  calc
    _ = ((∑ z, p z * (pred p X k z) ^ 2) - ∑ z, p z * (pred p X h z) ^ 2) +
        2 * ((∑ z, p z * ((X z - pred p X k z) * pred p X h z)) -
          ∑ z, p z * ((X z - pred p X h z) * pred p X h z)) := by
      simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by rw [hf, he]; ring

end UniversalClique.FiniteScore
