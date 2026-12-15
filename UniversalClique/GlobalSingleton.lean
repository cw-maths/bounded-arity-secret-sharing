module

public import UniversalClique.GlobalTests

/-!
# The global singleton and history budgets

Average each branch over the history used for that branch. The
conditional increments recover the global site observation followed
by the same reordering in both branches. The probability-zero choices
of normalized increments disappear from all these averages.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy HistoryChoice Finset PartitionSampling PartitionSampling.Template
open _root_.UniversalClique.Disjoint
open scoped Classical

variable {m R : ℕ} {Ω H W V A L Y X Z : Type}
  [Fintype Ω] [Fintype H] [Fintype W] [Fintype L] [Fintype X] [Fintype Z]
  {r : Records m Ω H W V A L} {d : Tests m Ω W L Y} {q p : Ω → ℝ}
  {hm : 2 * R ≤ m} {s : Bool} {o : Reading m R W Y X}
  {b : BranchTest (Context m R) H (Slots m R) X V A Z}

namespace Fits

variable [Fintype Y]

/-- The same site projection applies to both laws, independently of the
cutoff and the density update in the branch. -/
theorem full (h : Fits r d q p hm s o b) (hq : Change q p)
    (K : ℝ) (u : Context m R → Slots m R → H → X → ℝ)
    (j : Context m R) (i : Slots m R) :
    (raw r q p hm s o b).full ((raw r q p hm s o b).branch K b.hist u) j i =
      marginal (marginal q (d.view (site j i))) (o.recode j i) := by
  funext x
  refine Eq.trans ?_ (marginal_comp q (d.view (site j i)) (o.recode j i) x).symm
  refine Eq.trans ?_ (r.observation hq.nn _ _ _ _ (h.view j i) x)
  simp only [Merge.Raw.full, Merge.Raw.branch, h.history, slotHist]
  apply sum_congr rfl
  intro a _
  rcases (marginal_nonneg hq.nn (r.hist (selected hm s j)) a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  unfold raw
  rw [BranchTest.fromRecords_q _ _ _ _ _ _ _ _ _ _ _ ha]
  rfl

/-- The outer average of the testing pool discrepancy is controlled
by the global mean total variation distance. -/
theorem privacy {μ : Bool → Ω → ℝ} {Z' : Type} [Fintype Z']
    {b' : BranchTest (Context m R) H (Slots m R) X V A Z'}
    (hf : Fits r d (μ false) p hm false o b) (ht : Fits r d (μ true) p hm true o b')
    (hq : ∀ s, Change (μ s) p) (hr : 0 < R) (hpriv : d.privacy μ ≤ 1/4)
    (K : ℝ) (u v : Context m R → Slots m R → H → X → ℝ) :
    (∑ j, weight j * ∑ i, MergeUpper.tv
      ((raw r (μ false) p hm false o b).full
        ((raw r (μ false) p hm false o b).branch K b.hist u) j i)
      ((raw r (μ true) p hm true o b').full
        ((raw r (μ true) p hm true o b').branch K b'.hist v) j i)) ≤
      (Fintype.card (Slots m R) : ℝ) * (1/4) := by
  let f := fun i => MergeUpper.tv (marginal (μ false) (d.view i)) (marginal (μ true) (d.view i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpriv (Nat.cast_nonneg _))
  refine le_trans ?_ (mixed_sites f (tested m R) hr).le
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (weight_nonneg j)
  rw [hf.full (hq false), ht.full (hq true)]
  exact MergeUpper.tv_marginal _ _ _

variable [Fintype V] [Fintype A] {C : ℝ}

omit [Fintype Y] in
/-- Only the permuted history set is involved in the history budget. -/
theorem history_cost (h : Fits r d q p hm s o b) (he : r.Estimates q p C R) :
    (∑ j, b.w j * kl (b.hist j) (r.slotHist p hm s j)) ≤ 4*C*R := by
  rw [h.outer, h.history]
  exact (sample_history hm s (historyKL r.hist q p)).trans_le he.history

omit [Fintype Y] in
/-- The sum of mean divergences across the testing pool uses the
same one-site increment profile as the global history cutoff. -/
theorem cost (h : Fits r d q p hm s o b) (ref : Model r p) (hq : Change q p)
    (hp : ∀ z, 0 ≤ p z) (he : r.Estimates q p C R) (K : ℝ)
    (update : Context m R → Slots m R → H → X → ℝ) :
    (raw r q p hm s o b).cost ((raw r q p hm s o b).branch K b.hist update) b.w ≤
      (Fintype.card (Slots m R) : ℝ) * (4*C) := by
  rw [h.outer, show Fintype.card (Slots m R) = m - 2 * R from Fintype.card_fin _]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he.single (Nat.cast_nonneg _))
  refine le_of_eq (Eq.trans ?_ (sample_increments hm s (historyKL r.hist q p)))
  refine sum_congr rfl fun j _ => congrArg (weight j * ·) (sum_congr rfl fun i _ => ?_)
  refine Eq.trans ?_ (r.increment ref.toReference hq.nn hp hq.dom (selected hm s j) (site j i)
    (site_fresh hm s j i))
  simp only [Merge.Raw.siteCost, Merge.Raw.branch, h.history, slotHist]
  apply sum_congr rfl
  intro a _
  rcases (marginal_nonneg hq.nn (r.hist (selected hm s j)) a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  unfold raw
  rw [BranchTest.fromRecords_q _ _ _ _ _ _ _ _ _ _ _ ha,
    BranchTest.fromRecords_p _ _ _ _ _ _ _ _ _ _ _ ha]

end Fits

end UniversalClique.HistoryChain.Records
