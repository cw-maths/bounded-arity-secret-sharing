module

public import UniversalClique.ExternalDraw
public import UniversalClique.OrderedPacking

/-!
# The discarded history pays for its two observed columns

Fix the outer choice of sites and the history length. Under the original
reference law, the observations on disjoint pairs of columns are independent
after conditioning on the summary. Use the ordered pairing bound at each
positive-mass summary, then sum using the actual summary law. This uses
only the conditional part of the history divergence.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.External

open RelativeEntropy HistoryChain

variable {J I V H T F A L : Type} [Fintype H] [Fintype T]
  [Fintype F] [Fintype A] [Fintype L] [DecidableEq F]
  [Fintype I] (b : External J I V H T F A L)

/-- The history reference law. The product test bound is required only
for disjoint pairs of columns, and only at possible summaries under ρ.
The actual law of the history may correlate the columns arbitrarily. -/
structure ColumnLaw (j : J) (ρ : H → ℝ) : Prop where
  nn : ∀ h, 0 ≤ ρ h
  norm : ∑ h, ρ h = 1
  dom : ∀ h, 0 < b.hist j h → 0 < ρ h
  pair : ∀ t, 0 < marginal ρ (b.summary j) t → ∀ i k, i ≠ k →
    HistoryChain.given ρ (b.summary j) (b.observed j i k) t = b.reference j i k t
  packing : ∀ t, 0 < marginal ρ (b.summary j) t →
    ∀ e : (Fin (Fintype.card I / 2) × Bool) ↪ I,
      ProductBound (given ρ (b.summary j) id t)
        (fun i => b.observed j (e (i,false)) (e (i,true))) 1

omit [Fintype T] in
private theorem marginal_pos_of_dom {q p : H → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hd : ∀ x, 0 < q x → 0 < p x) (a : H → T)
    (t : T) (ht : 0 < marginal q a t) : 0 < marginal p a t := by
  refine lt_of_le_of_ne (marginal_nonneg hp _ _) ?_
  exact fun h => ht.ne' (marginal_zero_of_zero hq hp hd a t h.symm)

/-- Retain the entire history after conditioning on its summary.
The summary's own divergence is the exact saving in the KL budget. -/
theorem history_split (j : J) (ρ : H → ℝ) (hρ : b.ColumnLaw j ρ) :
    (∑ t, marginal (b.hist j) (b.summary j) t *
      kl (given (b.hist j) (b.summary j) id t) (given ρ (b.summary j) id t)) =
      kl (b.hist j) ρ -
        kl (marginal (b.hist j) (b.summary j)) (marginal ρ (b.summary j)) := by
  rw [kl_chain _ _ (b.hist_nn j) hρ.nn hρ.dom]
  have he := info_congr (fun h => (b.summary j h, id h)) id (b.hist j) ρ
    (fun h h' => by simp_all)
  have mid (p : H → ℝ) : marginal p id = p := by
    funext x
    classical
    simp [marginal]
  simp only [info, mid] at he
  rw [he]

theorem history_conditioning_le (j : J) (ρ : H → ℝ) (hρ : b.ColumnLaw j ρ) :
    (∑ t, marginal (b.hist j) (b.summary j) t *
      kl (given (b.hist j) (b.summary j) id t) (given ρ (b.summary j) id t)) ≤
      kl (b.hist j) ρ := by
  rw [history_split b j ρ hρ]
  apply sub_le_self
  refine kl_nonneg (marginal_nonneg (b.hist_nn j) _) (marginal_nonneg hρ.nn _)
    (marginal_pos_of_dom (b.hist_nn j) hρ.nn hρ.dom _) ?_ ?_
  · simpa only [mul_one, b.hist_sum] using
      marginal_sum (b.hist j) (b.summary j) (fun _ => 1)
  · simpa only [mul_one, hρ.norm] using marginal_sum ρ (b.summary j) (fun _ => 1)

variable [DecidableEq I]

omit [Fintype T] in
/-- At a possible summary, match the conditional column laws to the
pair marginals of the conditional history experiment. -/
theorem conditional_pair_bound (j : J) (ρ : H → ℝ) (hm : 2 ≤ Fintype.card I)
    (hρ : b.ColumnLaw j ρ) (t : T) (ht : 0 < marginal (b.hist j) (b.summary j) t) :
    (∑ i, ∑ k, if i = k then 0 else
      kl (given (b.hist j) (b.summary j) (b.observed j i k) t) (b.reference j i k t)) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) ≤
      2 * kl (given (b.hist j) (b.summary j) id t) (given ρ (b.summary j) id t) /
        ((Fintype.card I : ℝ) - 1) := by
  have ht' := marginal_pos_of_dom (b.hist_nn j) hρ.nn hρ.dom (b.summary j) t ht
  refine le_of_eq_of_le ?_ (OrderedPacking.pair_kl (b.column j) hm
    (given_nn _ id (b.hist_nn j) t) (given_nn _ id hρ.nn t)
    (given_dom _ id (b.hist_nn j) hρ.nn hρ.dom t) (given_sum _ id _ t ht)
    (given_sum _ id _ t ht') (hρ.packing t ht'))
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i = k
  · simp [hik]
  · simp only [ite_eq_right hik, marginal_given, Function.comp_id,
      ← hρ.pair t ht' i k hik]
    rfl

omit [Fintype H] [Fintype F] [Fintype A] [Fintype L] [DecidableEq F] in
private theorem weighted_pair_mean (w : T → ℝ) (f : I → I → T → ℝ) (D : ℝ) :
    (∑ i, ∑ k, if i = k then 0 else ∑ t, w t * f i k t) / D =
    ∑ t, w t * ((∑ i, ∑ k, if i = k then 0 else f i k t) / D) := by
  simp_rw [← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t i => ∑ k, w t * (if i = k then 0 else f i k t))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun t k => w t * (if i = k then 0 else f i k t))]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i = k <;> simp [hik]

/-- The conditional KL cost of two uniformly sampled distinct columns
is at most twice the history KL divided by the pool size minus one. -/
theorem mean_pairCost_le (j : J) (ρ : H → ℝ) (hm : 2 ≤ Fintype.card I)
    (hρ : b.ColumnLaw j ρ) :
    (∑ i, ∑ k, if i = k then 0 else b.pairCost j i k) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) ≤
      2 * kl (b.hist j) ρ / ((Fintype.card I : ℝ) - 1) := by
  have hm' : (1 : ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I from hm)
  let w := marginal (b.hist j) (b.summary j)
  let f := fun i k t =>
    kl (given (b.hist j) (b.summary j) (b.observed j i k) t) (b.reference j i k t)
  rw [show (∑ i, ∑ k, if i = k then 0 else b.pairCost j i k) =
    (∑ i, ∑ k, if i = k then 0 else ∑ t, w t * f i k t) from rfl, weighted_pair_mean]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.history_conditioning_le j ρ hρ) (by norm_num : (0:ℝ) ≤ 2))
    (sub_pos.mpr hm').le)
  conv_rhs => rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases (marginal_nonneg (b.hist_nn j) (b.summary j) t).eq_or_lt with ht | ht
  · simp [w, ← ht]
  · have h := mul_le_mul_of_nonneg_left (b.conditional_pair_bound j ρ hm hρ t ht) ht.le
    simpa only [f, w, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

end UniversalClique.Disjoint.External
