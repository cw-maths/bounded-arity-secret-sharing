module

public import UniversalClique.PosteriorCoarse

/-!
# Obtaining the native comparison from approximate weighted rows

The extra weights may depend on both the probe value and the public data.
They need not have sum one. On each public fibre first change the column
sums to their true values, then change the row sums. These two operations
cost at most two factors of two in the joint error.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {G X H Ω : Type} [Fintype G] [Fintype X] [Fintype H] [Fintype Ω]

private theorem fix_columns (a : G → X → ℝ) (w : G → ℝ) (b : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, |a i j - w i / (∑ k, w k) * (∑ k, a k j)|) ≤
      2 * ∑ i, ∑ j, |a i j - w i * b j| := by
  rw [sum_comm]
  conv_rhs => arg 2; rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  let c := ∑ k, w k
  have hc : 0 ≤ c := sum_nonneg fun k _ => hw k
  rcases hc.eq_or_lt with he|he
  · have hz (i : G) := (sum_eq_zero_iff_of_nonneg (fun k _ => hw k)).mp he.symm i (mem_univ _)
    simp only [hz,zero_div,zero_mul,sub_zero]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  let u := ∑ k, a k j
  calc
    _ ≤ (∑ i, |a i j - w i * b j|) + ∑ i, |w i * b j - w i / c * u| := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => abs_sub_le _ _ _
    _ ≤ _ := by
      rw [two_mul]
      refine add_le_add le_rfl ?_
      calc
        _ = ∑ i, w i / c * |u - c * b j| := by
          refine sum_congr rfl fun i _ => ?_
          have eq : w i * b j - w i / c * u = w i / c * (c * b j - u) := by
            field_simp
          rw [eq,abs_mul,abs_of_nonneg (div_nonneg (hw i) hc),abs_sub_comm]
        _ = |∑ i, (a i j - w i * b j)| := by
          rw [← sum_mul,← sum_div,div_self he.ne',one_mul,sum_sub_distrib,← sum_mul]
        _ ≤ _ := abs_sum_le_sum_abs _ _

private theorem fix_rows (a : G → X → ℝ) (w : G → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    (∑ i, ∑ j, |a i j - (∑ k, a i k) * (∑ k, a k j) / (∑ j, ∑ i, a i j)|) ≤
      2 * ∑ i, ∑ j, |a i j - w i * (∑ k, a k j)| := by
  let u (j) := ∑ k, a k j
  let m := ∑ j, u j
  have hu (j) : 0 ≤ u j := sum_nonneg fun i _ => ha i j
  have hm : 0 ≤ m := sum_nonneg fun j _ => hu j
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases hm.eq_or_lt with he|he
  · have hz (j : X) := (sum_eq_zero_iff_of_nonneg (fun k _ => hu k)).mp he.symm j (mem_univ _)
    change (∑ j, |a i j - (∑ k, a i k) * u j / m|) ≤ 2 * ∑ j, |a i j - w i * u j|
    simp only [hz,mul_zero,zero_div,sub_zero]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  let r := ∑ k, a i k
  calc
    _ ≤ (∑ j, |a i j - w i * u j|) + ∑ j, |w i * u j - r * u j / m| := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => abs_sub_le _ _ _
    _ ≤ _ := by
      rw [two_mul]
      refine add_le_add le_rfl ?_
      calc
        _ = ∑ j, u j / m * |r - w i * m| := by
          refine sum_congr rfl fun j _ => ?_
          have eq : w i * u j - r * u j / m = u j / m * (w i * m - r) := by
            field_simp
          rw [eq,abs_mul,abs_of_nonneg (div_nonneg (hu j) hm),abs_sub_comm]
        _ = |∑ j, (a i j - w i * u j)| := by
          rw [← sum_mul,← sum_div,div_self he.ne',one_mul,sum_sub_distrib,← mul_sum]
        _ ≤ _ := abs_sum_le_sum_abs _ _

theorem posterior_weight (p q : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) (w : G → H → ℝ)
    (ε : ℝ) (hp : ∀ z, 0 ≤ p z) (hw : ∀ a b, 0 ≤ w a b)
    (ht : tv (marginal p (fun z => (g z,x z,h z)))
      (fun t => w t.1 t.2.2 * marginal q (fun z => (x z,h z)) t.2) ≤ ε) :
    posteriorGap p g x h ≤ 4 * ε := by
  let a (i : G) (j : X) (t : H) := marginal p (fun z => (g z,x z,h z)) (i,j,t)
  have col (j t) : (∑ i, a i j t) = marginal p (fun z => (x z,h z)) (j,t) := by
    simp only [a,marginal]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp [ite_and]
  have row (i t) : (∑ j, a i j t) = marginal p (fun z => (g z,h z)) (i,t) := by
    simp only [a,marginal]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : g z = i <;> simp [e,ite_and]
  have total (t) : (∑ j, ∑ i, a i j t) = marginal p h t := by
    simp only [col,marginal]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp [ite_and]
  have flip (f : G × X × H → ℝ) :
      (∑ z, f z) = ∑ t, ∑ i, ∑ j, f (i,j,t) := by
    simp only [Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [posteriorGap_eq,tv,tv,flip,flip,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by norm_num)
  let b := fun j => marginal q (fun z => (x z,h z)) (j,t)
  let v := fun i => w i t
  have h₁ := fix_columns (fun i j => a i j t) v b (fun i => hw i t)
  have h₂ := fix_rows (fun i j => a i j t) (fun i => v i / ∑ k, v k)
    (fun i j => marginal_nonneg hp _ _)
  simp only [total] at h₂
  simp only [row,col] at h₂
  simp only [col] at h₁
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by rw [← mul_assoc]; norm_num [a,v,b]))

end UniversalClique.FiniteScore
