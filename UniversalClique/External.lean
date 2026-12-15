module

public import UniversalClique.BankKernel
public import UniversalClique.DisjointBanks

/-!
# External banks from observed columns

A history fixes a summary of external vertices and a column of arms for
each tested site. The history distribution may correlate the columns.
Each site updates its own external arms by conditioning each edge on
the observed arm. For the discarded history we compare the actual pair
of columns with independent reference columns at the same summary.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

/-- A bank facing one history pool. The summary may also record which
external sites the history selected. For untouched coordinates the
observed arm can be constant. -/
structure External (J I V H T F A L : Type) [Fintype H] [Fintype F]
    [Fintype A] [Fintype L] [DecidableEq F] where
  hist : J → H → ℝ
  summary : J → H → T
  column : J → I → H → F → A
  e : J → I → T → V → F → A → L → ℝ
  p : J → I → T → F → A → ℝ
  r : J → I → V → F → L → ℝ
  hist_nn : ∀ j h, 0 ≤ hist j h
  hist_sum : ∀ j, ∑ h, hist j h = 1
  valid : ∀ j i, BankKernel.Valid (e j i) (p j i) (r j i)
  support : ∀ j i h, 0 < hist j h →
    0 < BankKernel.near (p j i) (summary j h) (column j i h)

namespace External

variable {J I V H T F A L : Type} [Fintype H] [Fintype F]
    [Fintype A] [Fintype L] [DecidableEq F] (b : External J I V H T F A L)

/-- Supply the single-site laws used in the disjoint merge. The
normalization and absolute continuity statements include null histories. -/
def bank : Bank J I V H (F → L) where
  hist := b.hist
  prior j i := BankKernel.original (b.r j i)
  post j i h := BankKernel.posterior (b.e j i) (b.p j i) (b.r j i)
    (b.summary j h) (b.column j i h)
  hist_nn := b.hist_nn
  hist_sum := b.hist_sum
  prior_nn j i := BankKernel.original_nonneg (b.valid j i)
  prior_sum j i := BankKernel.original_sum (b.valid j i)
  post_nn j i h := BankKernel.posterior_nonneg (b.valid j i)
    (b.summary j h) (b.column j i h)
  post_sum j i h := BankKernel.posterior_sum (b.valid j i)
    (b.summary j h) (b.column j i h)
  ac j i h := BankKernel.posterior_ac (b.valid j i)
    (b.summary j h) (b.column j i h)

/-- Actual observations at two tested sites in a common history. -/
def observed (j : J) (i k : I) (h : H) : (F → A) × (F → A) :=
  (b.column j i h, b.column j k h)

/-- Independent reference observations for the two sites at fixed summary. -/
def reference (j : J) (i k : I) (t : T) (y : (F → A) × (F → A)) : ℝ :=
  BankKernel.near (b.p j i) t y.1 * BankKernel.near (b.p j k) t y.2

/-- Joint law of the opposite arms after both column updates. -/
def updated (j : J) (i k : I) (t : T) (y : (F → A) × (F → A)) (v v' : V)
    (x : (F → L) × (F → L)) : ℝ :=
  BankKernel.posterior (b.e j i) (b.p j i) (b.r j i) t y.1 v x.1 *
  BankKernel.posterior (b.e j k) (b.p j k) (b.r j k) t y.2 v' x.2

theorem support_pair (j : J) (i k : I) (h : H) (hh : 0 < b.hist j h) :
    0 < b.reference j i k (b.summary j h) (b.observed j i k h) :=
  mul_pos (b.support j i h hh) (b.support j k h hh)

theorem reference_nn (j : J) (i k : I) (t : T) (y : (F → A) × (F → A)) :
    0 ≤ b.reference j i k t y :=
  mul_nonneg (BankKernel.near_nonneg (b.valid j i) t y.1)
    (BankKernel.near_nonneg (b.valid j k) t y.2)

theorem reference_sum (j : J) (i k : I) (t : T) : ∑ y, b.reference j i k t y = 1 := by
  simp only [Fintype.sum_prod_type, reference, ← Finset.mul_sum,
    BankKernel.near_sum (b.valid j k), mul_one, BankKernel.near_sum (b.valid j i)]

theorem updated_nn (j : J) (i k : I) (t : T) (y : (F → A) × (F → A)) (v v' : V)
    (x : (F → L) × (F → L)) : 0 ≤ b.updated j i k t y v v' x :=
  mul_nonneg (BankKernel.posterior_nonneg (b.valid j i) t y.1 v x.1)
    (BankKernel.posterior_nonneg (b.valid j k) t y.2 v' x.2)

theorem updated_sum (j : J) (i k : I) (t : T) (y : (F → A) × (F → A)) (v v' : V) :
    ∑ x, b.updated j i k t y v v' x = 1 := by
  simp only [Fintype.sum_prod_type, updated, ← Finset.mul_sum,
    BankKernel.posterior_sum (b.valid j k), mul_one, BankKernel.posterior_sum (b.valid j i)]

/-- These columns contain all history information needed for the updates
once the summary is fixed. -/
theorem updated_observed (j : J) (i k : I) (h : H) (v v' : V)
    (x : (F → L) × (F → L)) :
    b.updated j i k (b.summary j h) (b.observed j i k h) v v' x =
      b.bank.post j i h v x.1 * b.bank.post j k h v' x.2 := rfl

/-- Averaging the updates over the independent reference columns
restores both prior laws at once, for every fixed summary. -/
theorem restore_pair (j : J) (i k : I) (t : T) (v v' : V) (x : (F → L) × (F → L)) :
    (∑ y, b.reference j i k t y * b.updated j i k t y v v' x) =
      b.bank.prior j i v x.1 * b.bank.prior j k v' x.2 :=
  BankKernel.restore_pair (b.valid j i) (b.valid j k) t t v v' x.1 x.2

end External
end UniversalClique.Disjoint
