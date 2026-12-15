module

public import UniversalClique.KeyEntropy
public import UniversalClique.Setup

/-!
# Passing from probability mass functions to real key weights

Projecting a finite probability mass function commutes with taking
real weights. The conditional key probabilities are the joint masses
divided by the public mass. A fixed point mass completes the kernel at
null public values.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open BoundedArity RelativeEntropy Finset
open scoped ENNReal Classical

def weights {Y : Type} (μ : PMF Y) (y : Y) : ℝ := (μ y).toReal

theorem weights_nn {Y : Type} (μ : PMF Y) (y : Y) : 0 ≤ weights μ y := ENNReal.toReal_nonneg

theorem weights_sum {Y : Type} [Fintype Y] (μ : PMF Y) : ∑ y, weights μ y = 1 := by
  have hs := μ.tsum_coe
  rw [tsum_fintype] at hs
  unfold weights
  rw [← ENNReal.toReal_sum (fun y _ => μ.apply_ne_top y), hs, ENNReal.toReal_one]

theorem weights_map {Ω Y : Type} [Fintype Ω] (μ : PMF Ω) (f : Ω → Y) :
    marginal (weights μ) f = weights (μ.map f) := by
  funext y
  rw [weights, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · unfold marginal
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = y <;> simp [h, Ne.symm, weights]
  · intro x _
    split
    · exact μ.apply_ne_top x
    · simp

/-- Finite-score entropy uses nats and the scheme budget uses bits. -/
theorem weights_entropy {Y : Type} [Fintype Y] (μ : PMF Y) :
    entropy (weights μ) = Real.log 2 * pmfEntropyReal μ := by
  rw [entropy, pmfEntropyReal_eq_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_div_cancel₀ _ log_two_pos.ne', Real.negMulLog_def]
  simp [weights]

/-- Each joint law of the public tag and an individual key factors into
the public law and that key's conditional probability kernel. -/
theorem finite_factor {W X I : Type} [Fintype W] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty X]
    (μ : PMF (W × (I → X))) :
    ∃ p : W → I → X → ℝ, (∀ w i x, 0 ≤ p w i x) ∧ (∀ w i, ∑ x, p w i x = 1) ∧
      ∀ i w x, marginal (weights μ) (coord i) (w,x) = weights (μ.map Prod.fst) w * p w i x := by
  let r := weights (μ.map Prod.fst)
  let u := fun i => marginal (weights μ) (coord i)
  have hu (i : I) (w : W) (x : X) : 0 ≤ u i (w,x) := marginal_nonneg (weights_nn μ) _ _
  have hsum (i : I) (w : W) : ∑ x, u i (w,x) = r w := by
    have h := marginal_sum (u i) Prod.fst (fun v => if v = w then 1 else 0)
    have e : marginal (u i) Prod.fst = r := by
      unfold u r
      rw [weights_map, weights_map, PMF.map_comp]
      rfl
    rw [e, Fintype.sum_prod_type] at h
    conv_rhs at h => rw [sum_comm]
    simpa [mul_ite] using h.symm
  let x₀ := Classical.choice (inferInstance : Nonempty X)
  let p := fun (w : W) (i : I) (x : X) =>
    if r w = 0 then (if x = x₀ then (1 : ℝ) else 0) else u i (w,x) / r w
  refine ⟨p, ?_, ?_, ?_⟩
  · intro w i x
    unfold p
    split
    · split <;> norm_num
    · exact div_nonneg (hu i w x) (weights_nn _ _)
  · intro w i
    by_cases h : r w = 0
    · simp [p, h]
    · simp only [p, ite_eq_right h, div_eq_mul_inv, ← sum_mul, hsum, mul_inv_cancel₀ h]
  · intro i w x
    change u i (w,x) = r w * p w i x
    by_cases h : r w = 0
    · have hz := (sum_eq_zero_iff_of_nonneg (fun y _ => hu i w y)).mp ((hsum i w).trans h)
      rw [h, zero_mul, hz x (mem_univ x)]
    · simp only [p, ite_eq_right h, mul_div_cancel₀ _ h]

end UniversalClique.FiniteScore
