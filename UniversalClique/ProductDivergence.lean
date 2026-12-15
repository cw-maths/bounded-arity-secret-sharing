module

public import UniversalClique.KeyEntropy
public import UniversalClique.ProductObservation

/-!
# Divergence from the conditional product of individual key laws

The reference keeps the public law and draws each key from its
conditional marginal. For any selected set the relative entropy is
the sum of its individual conditional entropies minus its joint
conditional entropy. All logarithms are natural.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

theorem entropy_pullback {Ω Y : Type} [Fintype Ω] [Fintype Y]
    (q : Ω → ℝ) (f : Ω → Y) :
    (∑ z, q z * Real.log (marginal q f (f z))) = -entropy (marginal q f) := by
  rw [entropy, neg_neg, marginal_sum q f (fun y => Real.log (marginal q f y))]

variable {I W X : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype X]
    (q : W × (I → X) → ℝ) (r : W → ℝ) (p : W → I → X → ℝ)
    (hq : ∀ z, 0 ≤ q z) (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x)
    (hp1 : ∀ w i, ∑ x, p w i x = 1)
    (hrq : ∀ w, marginal q Prod.fst w = r w)
    (hpq : ∀ i w x, marginal q (coord i) (w,x) = r w * p w i x)

include hq hr hp hrq hpq

private theorem supported (z : W × (I → X)) (hz : 0 < q z) :
    0 < r z.1 ∧ ∀ i, 0 < p z.1 i (z.2 i) := by
  constructor
  · exact (hr _).lt_of_ne fun h => (marginal_pos hq hz Prod.fst).ne' ((hrq _).trans h.symm)
  · intro i
    apply (hp _ _ _).lt_of_ne
    intro h
    exact (marginal_pos hq hz (coord i)).ne'
      ((hpq i z.1 (z.2 i)).trans (by rw [← h, mul_zero]))

/-- Every atom with positive joint mass has positive product mass. -/
theorem product_dom : ∀ z, 0 < q z → 0 < product r p z := by
  intro z hz
  obtain ⟨ha,hb⟩ := supported q r p hq hr hp hrq hpq z hz
  exact mul_pos ha (prod_pos fun i _ => hb i)

include hp1 in
theorem product_kl (S : Finset I) :
    kl (marginal q (observe S)) (marginal (product r p) (observe S)) =
      (∑ i ∈ S, (entropy (marginal q (coord i)) - entropy r)) -
        (entropy (marginal q (observe S)) - entropy r) := by
  have hpublic : (∑ z, q z * Real.log (r z.1)) = -entropy r := by
    rw [← funext hrq]
    exact entropy_pullback q Prod.fst
  have hkey (i : I) : (∑ z, q z * Real.log (p z.1 i (z.2 i))) =
      -(entropy (marginal q (coord i)) - entropy r) := by
    rw [neg_sub, ← neg_sub_neg, ← entropy_pullback q (coord i), ← hpublic, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (hq z).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨ha,hb⟩ := supported q r p hq hr hp hrq hpq z hz
    rw [show coord i z = (z.1,z.2 i) from rfl]
    rw [hpq, Real.log_mul ha.ne' (hb i).ne']
    ring
  have hm : (∑ z, q z * ∑ i ∈ S, Real.log (p z.1 i (z.2 i))) =
      -(∑ i ∈ S, (entropy (marginal q (coord i)) - entropy r)) := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [hkey, sum_neg_distrib]
  rw [kl, marginal_sum q (observe S)
    (fun u => Real.log (marginal q (observe S) u / marginal (product r p) (observe S) u))]
  calc
    _ = ∑ z, q z * (Real.log (marginal q (observe S) (observe S z)) -
          (Real.log (r z.1) + ∑ i ∈ S, Real.log (p z.1 i (z.2 i)))) := by
      refine sum_congr rfl fun z _ => ?_
      rcases (hq z).eq_or_lt with hz|hz
      · simp [← hz]
      obtain ⟨ha,hb⟩ := supported q r p hq hr hp hrq hpq z hz
      have he : 0 < ∏ i ∈ S, p z.1 i (z.2 i) := prod_pos fun i _ => hb i
      rw [product_observe r p hp1, Real.log_div (marginal_pos hq hz (observe S)).ne'
        (mul_pos ha he).ne', Real.log_mul ha.ne' he.ne', Real.log_prod fun i _ => (hb i).ne']
    _ = _ := by
      conv_lhs => simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      rw [entropy_pullback, hpublic, hm]
      ring

end UniversalClique.FiniteScore
