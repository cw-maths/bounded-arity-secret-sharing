module

public import UniversalClique.External
public import UniversalClique.ConditionalColumns
public import UniversalClique.BankTrials

/-!
# The comparison projection from the external edge law

The cost is expressed on the original history alone. The internal record
of the tested pair integrates out, as do the retained branch's history
and its external-arm draws.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open RelativeEntropy HistoryChain ColumnProjection

variable {J I V H T F A L : Type} [Fintype H] [Fintype T]
  [Fintype F] [Fintype A] [Fintype L] [DecidableEq F]

namespace External

variable (b : External J I V H T F A L)

/-- Divergence of two observed columns given the selected sites and
their vertices, averaged using the true marginal on that summary. -/
def pairCost (j : J) (i k : I) : ℝ :=
  ∑ t, marginal (b.hist j) (b.summary j) t *
    kl (given (b.hist j) (b.summary j) (b.observed j i k) t) (b.reference j i k t)

variable {Y M Z : Type} [Fintype Y] [Fintype Z] (c : Core J I Y V M Z)

/-- Given a tested pair and the actual history, its two column values
determine both posterior updates. -/
def discard : b.bank.Columns c T ((F → A) × (F → A)) :=
  conditional _ _ _
    (fun z => b.summary z.1)
    (fun z => b.observed z.1 z.2.1 z.2.2.1)
    (fun z => b.reference z.1 z.2.1 z.2.2.1)
    (fun z t y => b.updated z.1 z.2.1 z.2.2.1 t y
      (c.vertex z.1 z.2.1 (c.left z.1 z.2.1 z.2.2.1 z.2.2.2))
      (c.vertex z.1 z.2.2.1 (c.right z.1 z.2.1 z.2.2.1 z.2.2.2)))
    (fun z => b.hist_nn z.1) (fun z => b.hist_sum z.1)
    (fun _ => b.reference_nn _ _ _) (fun _ => b.reference_sum _ _ _)
    (fun _ t y => b.updated_nn _ _ _ t y _ _) (fun _ t y => b.updated_sum _ _ _ t y _ _)
    (fun _ h hh => b.support_pair _ _ _ h hh) (fun _ _ => rfl)
    (fun _ t => b.restore_pair _ _ _ t _ _)

variable [Fintype J] [Fintype I]

theorem cost_eq (w : Draw J I Z → ℝ) :
    (b.discard c).cost w = ∑ z, w z * b.pairCost z.1 z.2.1 z.2.2.1 := by
  refine Finset.sum_congr rfl fun z _ => congrArg (w z * ·) ?_
  exact posterior_average (b.hist z.1) (b.summary z.1) (b.observed z.1 z.2.1 z.2.2.1)
    (b.reference z.1 z.2.1 z.2.2.1) (fun t q => kl q (b.reference z.1 z.2.1 z.2.2.1 t))

end External

end UniversalClique.Disjoint
