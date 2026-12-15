module

public import UniversalClique.SingleTrials

/-!
# Averaging a single-history test over ordered distinct pairs

The test index records the outer choice and history together with two
different sites. The subtype makes the distinctness proof available
when applying the estimates for the pair law. The averaging formula
rewrites the result as a sum with zero diagonal.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

abbrev TestIndex (J H I : Type) := J × H × {p : I × I // p.1 ≠ p.2}

variable {J H I : Type} [Fintype I] (w : J → ℝ) (h : J → H → ℝ)

def testMass (t : TestIndex J H I) : ℝ :=
  w t.1 * h t.1 t.2.1 / ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))

theorem testMass_nn (hw : ∀ j, 0 ≤ w j) (hh : ∀ j a, 0 ≤ h j a)
    (hn : 1 < (Fintype.card I : ℝ)) (t : TestIndex J H I) : 0 ≤ testMass w h t :=
  div_nonneg (mul_nonneg (hw _) (hh _ _))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn.le))

variable [DecidableEq I]

private theorem distinct_sum (f : I → I → ℝ) :
    (∑ q : {p : I × I // p.1 ≠ p.2}, f q.val.1 q.val.2) =
      ∑ i, ∑ k, if i = k then 0 else f i k := by
  let s := Finset.univ.filter (fun p : I × I => p.1 ≠ p.2)
  have hs : ∀ p : I × I, p ∈ s ↔ p.1 ≠ p.2 := by simp [s]
  rw [← Finset.sum_subtype s hs (fun p => f p.1 p.2)]
  unfold s
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [ne_eq, ite_not]

variable [Fintype J] [Fintype H]

theorem testMass_mean (f : J → H → I → I → ℝ) :
    (∑ t : TestIndex J H I, testMass w h t * f t.1 t.2.1 t.2.2.val.1 t.2.2.val.2) =
      ∑ j, w j * ∑ a, h j a * ((∑ i, ∑ k, if i = k then 0 else f j a i k) /
        ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))) := by
  simp only [Fintype.sum_prod_type, testMass, ← Finset.mul_sum, distinct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem testMass_sum (hw1 : ∑ j, w j = 1) (hh1 : ∀ j, ∑ a, h j a = 1)
    (hn : 1 < (Fintype.card I : ℝ)) : ∑ t : TestIndex J H I, testMass w h t = 1 := by
  have hd (i : I) : (∑ k, if i = k then (0 : ℝ) else 1) = (Fintype.card I : ℝ) - 1 := by
    calc
      _ = ∑ k, ((1 : ℝ) - if i = k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases e : i = k <;> simp [e]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hn' := mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hn)
  have hmean := testMass_mean w h (fun _ _ (_ _ : I) => 1)
  simpa only [mul_one, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hn'.ne',
    hh1, hw1] using hmean

end UniversalClique.Disjoint
