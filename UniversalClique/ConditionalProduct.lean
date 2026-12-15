module

public import UniversalClique.SplitLaw
public import UniversalClique.ProductDivergence

/-!
# Conditional mutual information as relative entropy

Evaluate the divergence to the conditionally independent law on the
three observed coordinates. Only these three alphabets need be finite.
The conversion factor accounts for the entropy budget being in bits.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem split_entropy (q : X × Y × Z → ℝ) (hq : ∀ a, 0 ≤ q a) :
    kl q (splitLaw q) =
      entropy (marginal q (fun a => (a.1,a.2.2))) + entropy (marginal q Prod.snd) -
        entropy (marginal q (fun a => a.2.2)) - entropy q := by
  let xz := fun a : X × Y × Z => (a.1,a.2.2)
  let yz := fun a : X × Y × Z => a.2
  let z := fun a : X × Y × Z => a.2.2
  calc
    _ = ∑ a, q a * (Real.log (q a) -
        (Real.log (marginal q xz (xz a)) + Real.log (marginal q yz (yz a)) -
          Real.log (marginal q z (z a)))) := by
      refine sum_congr rfl fun a _ => ?_
      rcases (hq a).eq_or_lt with ha|ha
      · simp only [← ha, zero_mul]
      have hx := marginal_pos hq ha xz
      have hy := marginal_pos hq ha yz
      have hz := marginal_pos hq ha z
      change q a * Real.log (q a / (marginal q xz (xz a) * marginal q yz (yz a) /
        marginal q z (z a))) = _
      rw [Real.log_div ha.ne' (div_pos (mul_pos hx hy) hz).ne',
        Real.log_div (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne']
    _ = _ := by
      have he : (∑ a, q a * Real.log (q a)) = -entropy q := by rw [entropy, neg_neg]
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, he, entropy_pullback]
      dsimp only [xz, yz, z]
      ring

theorem split_cost {Ω : Type} (μ : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) :
    let q := weights (μ.map (fun w => (x w, y w, z w)))
    kl q (splitLaw q) = Real.log 2 * cmi μ x y z := by
  dsimp only
  rw [split_entropy _ (weights_nn _)]
  simp only [weights_map, PMF.map_comp, weights_entropy, Function.comp_def, cmi, mul_sub, mul_add]

end UniversalClique.FiniteScore
