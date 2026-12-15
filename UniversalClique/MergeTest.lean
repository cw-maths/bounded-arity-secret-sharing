module

public import UniversalClique.MergeLower
public import UniversalClique.MergeUpper

/-!
# One statistic for both sides of the disjoint-history argument

These theorems apply to finite merged experiments. They do not assume
that the two secret values can generate compatible histories. The
hypotheses concerning the reference update and the two projections onto
the discarded columns are explicit. Obtaining them from the experiment
of Lemma 1 is a separate problem.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open MergeUpper

/-- Sample space including the two histories and the tested pair record. -/
abbrev Trial (J A B I Z : Type) := Context J A B × I × I × Z

namespace Experiment

variable {J A B I X V L Z : Type} (m : Experiment J A B I X V L Z)

/-- One tilt from each of the two sites in the first branch. -/
def f₀ (ω : Trial J A B I Z) : ℝ :=
  let (h,i,k,z) := ω
  m.first.tilt h.1 i h.2.1 (m.left h i k z) * m.first.tilt h.1 k h.2.1 (m.right h i k z)

/-- One tilt from each of the two sites in the second branch. -/
def f₁ (ω : Trial J A B I Z) : ℝ :=
  let (h,i,k,z) := ω
  m.second.tilt h.1 i h.2.2 (m.left h i k z) * m.second.tilt h.1 k h.2.2 (m.right h i k z)

variable [Fintype I] [DecidableEq I]

/-- Probability of an entire trial. Diagonal outcomes have zero mass. -/
def law (ω : Trial J A B I Z) : ℝ :=
  let (h,i,k,z) := ω
  if i = k then 0 else
    m.weight h * m.pair h i k z / ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))

variable [Fintype J] [Fintype A] [Fintype B] [Fintype X] [Fintype Z]

omit [Fintype X] in
/-- The same statistic expressed as a product of site tests or of
branch tests. No distributional assumptions enter the rearrangement. -/
theorem statistic :
    (∑ ω, m.law ω * (m.f₀ ω * m.f₁ ω)) =
      (∑ h, m.weight h * m.pairSum h) /
        ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ)) := by
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Fintype.sum_prod_type, pairSum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : i = k
  · simp [law, e]
  simp only [law, ite_eq_right e, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [f₀, f₁, test]
  ring

variable {m} {K : ℝ} (v : m.Valid K)
include v

theorem law_nonneg (hn : 1 < (Fintype.card I : ℝ)) (ω : Trial J A B I Z) :
    0 ≤ m.law ω := by
  obtain ⟨h, i, k, z⟩ := ω
  simp only [law]
  split
  · exact le_rfl
  next e =>
    exact div_nonneg (mul_nonneg (weight_nn v h) ((v.coupling h i k e).nonneg z))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn.le))

/-- The explicit sampling weights sum to one when at least two sites
are available. No values on the diagonal need to be specified correctly. -/
theorem law_sum (hn : 1 < (Fintype.card I : ℝ)) : ∑ ω, m.law ω = 1 := by
  let n := (Fintype.card I : ℝ)
  have hn' : 0 < n := lt_trans zero_lt_one hn
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hp (h : Context J A B) (i k : I) (e : i ≠ k) : ∑ z, m.pair h i k z = 1 := by
    simpa only [mul_one, v.site_sum] using (v.coupling h i k e).left (fun _ => 1)
  rw [Fintype.sum_prod_type, ← weight_sum v]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  have hi (i : I) : (∑ q : I × Z, m.law (h, i, q)) = m.weight h / n := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ k, (m.weight h / (n * (n - 1)) -
          if i = k then m.weight h / (n * (n - 1)) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases e : i = k
        · simp [law, e]
        simp only [law, ite_eq_right e, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hp h i k e,
          mul_one, sub_zero, n]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
        change n * _ - _ = _
        field_simp
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hn'.ne'

variable [Fintype V] [Fintype L]

/-- Quantitative obstruction in one finite experiment. The projection
witnesses in HasComparison can differ for the two secrets, but both
refer to the same decoder and the same distribution of trials. -/
theorem tradeoff (hn : 1 < (Fintype.card I : ℝ))
    (t : ℝ) (ht : 0 ≤ t)
    (ho : (Fintype.card I : ℝ) * t ≤ ∑ j, m.w j * ∑ i, m.overlap j i)
    (d : Trial J A B I Z → Bool) {e₀ e₁ D₀ D₁ : ℝ}
    (c₀ : HasComparison m.law d false m.f₀ K e₀ D₀)
    (c₁ : HasComparison m.law d true m.f₁ K e₁ D₁) :
    let n := (Fintype.card I : ℝ)
    n * t ^ 4 ≤ 2 * K ^ 4 + (n - 1) * K ^ 2 *
      ((e₀ + K ^ 2 * Real.sqrt (D₀ / 2)) + (e₁ + K ^ 2 * Real.sqrt (D₁ / 2))) := by
  have h₀ : ∀ ω, 0 ≤ m.f₀ ω ∧ m.f₀ ω ≤ K ^ 2 := by
    rintro ⟨h, i, k, z⟩
    exact product_bound (v.f₀ _ _ _ _) (v.f₀ _ _ _ _)
  have h₁ : ∀ ω, 0 ≤ m.f₁ ω ∧ m.f₁ ω ≤ K ^ 2 := by
    rintro ⟨h, i, k, z⟩
    exact product_bound (v.f₁ _ _ _ _) (v.f₁ _ _ _ _)
  have hu := merged_upper (law_nonneg v hn) h₀ h₁ c₀ c₁
  have hn' := lt_trans zero_lt_one hn
  rw [statistic, div_le_iff₀ (mul_pos hn' (sub_pos.mpr hn))] at hu
  have hl := (pair_lower v t ht ho).trans hu
  dsimp only
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hl]

end Experiment
end UniversalClique.Merge
