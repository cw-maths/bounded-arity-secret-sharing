module

public import UniversalClique.PairLaw
public import UniversalClique.Overlap
public import UniversalClique.RelativeEntropy

/-!
# A whole pool of tested sites

For a fixed choice of histories the pair laws need only agree on their
one-site marginals. They need not come from a single joint experiment on
all tested sites. We construct the conditional means on each finite
alphabet and bound the error in passing to ordered distinct pairs.
-/

@[expose] public section

noncomputable section

namespace UniversalClique.Pool

open ArmEnergy RelativeEntropy
open scoped Classical

variable {X Y I V A Z : Type*} [Fintype X] [Fintype Y]

/-- Conditional mean on an observed fibre, with value zero on empty fibres. -/
def mean (p F : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  marginal (fun x => p x * F x) f y / marginal p f y

theorem isMean {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (F : X → ℝ) (f : X → Y) :
    IsMean p F f (mean p F f) := by
  intro g
  simp only [← mul_assoc]
  rw [← marginal_sum (fun x => p x * F x) f g]
  simp only [mul_assoc]
  rw [← marginal_sum p f (fun y => mean p F f y * g y)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, mean]
  by_cases h : marginal p f y = 0
  · have hz : marginal (fun x => p x * F x) f y = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split
      next he =>
        rcases (hp x).eq_or_lt with h0 | h0
        · simp only [← h0, zero_mul]
        · exact ((marginal_pos hp h0 f).ne' (he.symm ▸ h)).elim
      next => rfl
    simp only [hz, h, zero_mul]
  · rw [mul_div_cancel₀ _ h]

variable [Fintype I] [Fintype Z] [Fintype V] [Fintype A] [DecidableEq I]

/-- Finite lower estimate before averaging over histories.
A dummy constant arm may be used for the diagonal. -/
theorem distinct_lower (p F : I → X → ℝ) (v : I → X → V) (a : I → I → X → A)
    (r : I → I → Z → ℝ) (l u : I → I → Z → X)
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hind : ∀ i, IndependentArms (p i) (v i) (a i))
    (hpair : ∀ i j, i ≠ j → PairLaw.Coupling (p i) (p j) (v i) (v j)
      (a i j) (a j i) (r i j) (l i j) (u i j))
    (K : ℝ) (hK : ∀ i x, F i x ^ 2 ≤ K ^ 4) :
    (∑ i, ∑ x, p i x * F i x) ^ 2 - (Fintype.card I : ℝ) * (K ^ 4 + K ^ 4) ≤
      ∑ i, ∑ j, if i = j then 0 else
        ∑ z, r i j z * (F i (l i j z) * F j (u i j z)) := by
  let μ := fun i => mean (p i) (F i) (v i)
  let q := fun i j => mean (p i) (F i) (fun x => (v i x, a i j x))
  let e := fun i j => ∑ x, p i x * (q i j (v i x, a i j x) - μ i (v i x)) ^ 2
  have hv (i) : IsMean (p i) (F i) (v i) (μ i) := isMean (hp i) _ _
  have hq (i j) : IsMean (p i) (F i) (fun x => (v i x, a i j x)) (q i j) :=
    isMean (hp i) _ _
  refine distinct_pair_sum (fun i => ∑ x, p i x * F i x)
    (fun i j => ∑ z, r i j z * (F i (l i j z) * F j (u i j z))) e _ _ ?_ ?_ ?_ ?_
  · exact fun i => Finset.sum_nonneg fun x _ => mul_nonneg (hp i x) (sq_nonneg _)
  · exact fun i => centered_arm_energy _ _ _ _ (μ i) (q i) (hp i) (hp1 i)
      (hind i) (hv i) (hq i) K (hK i)
  · intro i
    refine (Overlap.square_mean_le (p i) (F i) (hp i) (hp1 i)).trans ?_
    calc
      _ ≤ ∑ x, p i x * K ^ 4 := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hK i x) (hp i x)
      _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]
  · exact fun i j h => PairLaw.pair_bound (hpair i j h) (hv i) (hv j) (hq i j) (hq j i)

end UniversalClique.Pool
