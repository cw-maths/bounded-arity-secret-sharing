module

public import UniversalClique.BranchTest

/-!
# The two single-history tests of a plan

Both tests use the same observed records and the same decoder. The
first reports failure on a true answer, the second on a false answer.
The error formulas identify the projected local tilts with the weights
in the discarded-history comparison.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.Plan

variable {J I Y V L Z A B U W D : Type}
  [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U] [Fintype W]
  (b : Plan J I Y V L Z A B U W)
  (d : Draw J I Z → U × U → W × W → Bool)

/-- The first history is kept and the second bank is at its prior. -/
def test₀ : BranchTest J A I (Site Y U W) V L (Pair Z U W) where
  w := b.w
  hist := b.first.hist
  site := b.single₀
  pair := b.onePair₀
  left j i k := BankCoupling.left (b.core.left j i k)
  right j i k := BankCoupling.right (b.core.right j i k)
  vertex j i x := b.core.vertex j i x.1
  arm j i k x := b.core.arm j i k x.1
  fail j i k z := d (j,i,k,z.1) z.2.1 z.2.2
  w_nn := b.prob
  w_sum := b.norm
  hist_nn := b.first.hist_nn
  hist_sum := b.first.hist_sum
  site_sum j i a := BankCoupling.site_sum _ _ _ _ (b.core.norm j i)
    (b.first.post_sum j i a) (b.second.prior_sum j i)
  coupling := b.coupling₀

/-- The second history is kept and the first bank is at its prior. -/
def test₁ : BranchTest J B I (Site Y U W) V L (Pair Z U W) where
  w := b.w
  hist := b.second.hist
  site := b.single₁
  pair := b.onePair₁
  left j i k := BankCoupling.left (b.core.left j i k)
  right j i k := BankCoupling.right (b.core.right j i k)
  vertex j i x := b.core.vertex j i x.1
  arm j i k x := b.core.arm j i k x.1
  fail j i k z := !(d (j,i,k,z.1) z.2.1 z.2.2)
  w_nn := b.prob
  w_sum := b.norm
  hist_nn := b.second.hist_nn
  hist_sum := b.second.hist_sum
  site_sum j i t := BankCoupling.site_sum _ _ _ _ (b.core.norm j i)
    (b.first.prior_sum j i) (b.second.post_sum j i t)
  coupling := b.coupling₁

variable [Fintype D] [Fintype I] [DecidableEq I]

private theorem fail_false (ans : Bool) (x : ℝ) :
    (if ans = false then 0 else x) = (if ans then x else 0) := by cases ans <;> rfl

private theorem fail_true (ans : Bool) (x : ℝ) :
    (if ans = true then 0 else x) = (if !ans then x else 0) := by cases ans <;> rfl

theorem test₀_error (s : LocalData J A I (Site Y U W) (Pair Z U W) D) (K : ℝ) :
    (b.test₀ d).error s K = b.error₀ ((b.test₀ d).raw s) K d := by
  rw [error₀_eq]
  simp only [failedTest₀, failure₀, fail_false]
  rfl

theorem test₁_error (s : LocalData J B I (Site Y U W) (Pair Z U W) D) (K : ℝ) :
    (b.test₁ d).error s K = b.error₁ ((b.test₁ d).raw s) K d := by
  rw [error₁_eq]
  simp only [failedTest₁, failure₁, fail_true]
  rfl

end UniversalClique.Disjoint.Plan
