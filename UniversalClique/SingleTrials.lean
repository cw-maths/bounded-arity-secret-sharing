module

public import UniversalClique.BankTrials

/-!
# One-history pair tests

Reindex the retained tests in the column comparison as a draw of a
history, an ordered distinct pair and its observations. The bank facing
that history uses the updated law. The opposite bank is drawn from its
prior. The same decoder is evaluated on the pair in both cases.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.Plan

open Merge TrialSampling

variable {J I Y V L Z A B U W D E : Type}

private def order {X Q : Type} : Kept J I Z A X × Q ≃ J × A × I × I × Z × X × Q where
  toFun y :=
    let (((j,i,k,z),a,x),q) := y
    (j,a,i,k,z,x,q)
  invFun y :=
    let (j,a,i,k,z,x,q) := y
    (((j,i,k,z),a,x),q)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U]
    [Fintype W] (b : Plan J I Y V L Z A B U W)

/-- Pair law given one history in the first pool. -/
def onePair₀ (j : J) (a : A) (i k : I) : Pair Z U W → ℝ :=
  BankCoupling.pair (b.core.pair j i k) (b.core.left j i k) (b.core.right j i k)
    (b.core.vertex j i) (b.core.vertex j k)
    (b.first.post j i a) (b.first.post j k a) (b.second.prior j i) (b.second.prior j k)

/-- Pair law given one history in the second pool. -/
def onePair₁ (j : J) (t : B) (i k : I) : Pair Z U W → ℝ :=
  BankCoupling.pair (b.core.pair j i k) (b.core.left j i k) (b.core.right j i k)
    (b.core.vertex j i) (b.core.vertex j k)
    (b.first.prior j i) (b.first.prior j k) (b.second.post j i t) (b.second.post j k t)

/-- The marginals of the pair with only the first bank updated are
precisely the corresponding one-site laws. -/
theorem coupling₀ (j : J) (a : A) (i k : I) (h : i ≠ k) :
    PairLaw.Coupling (b.single₀ j i a) (b.single₀ j k a)
      (fun x => b.core.vertex j i x.1) (fun x => b.core.vertex j k x.1)
      (fun x => b.core.arm j i k x.1) (fun x => b.core.arm j k i x.1)
      (b.onePair₀ j a i k) (BankCoupling.left (b.core.left j i k))
      (BankCoupling.right (b.core.right j i k)) :=
  BankCoupling.extend (b.core.coupling j i k h) _ _ _ _
    (b.first.post_nn _ _ _) (b.first.post_nn _ _ _)
    (b.second.prior_nn _ _) (b.second.prior_nn _ _)
    (b.first.post_sum _ _ _) (b.first.post_sum _ _ _)
    (b.second.prior_sum _ _) (b.second.prior_sum _ _)

/-- The second-bank version uses the same core. -/
theorem coupling₁ (j : J) (t : B) (i k : I) (h : i ≠ k) :
    PairLaw.Coupling (b.single₁ j i t) (b.single₁ j k t)
      (fun x => b.core.vertex j i x.1) (fun x => b.core.vertex j k x.1)
      (fun x => b.core.arm j i k x.1) (fun x => b.core.arm j k i x.1)
      (b.onePair₁ j t i k) (BankCoupling.left (b.core.left j i k))
      (BankCoupling.right (b.core.right j i k)) :=
  BankCoupling.extend (b.core.coupling j i k h) _ _ _ _
    (b.first.prior_nn _ _) (b.first.prior_nn _ _)
    (b.second.post_nn _ _ _) (b.second.post_nn _ _ _)
    (b.first.prior_sum _ _) (b.first.prior_sum _ _)
    (b.second.post_sum _ _ _) (b.second.post_sum _ _ _)

variable [Fintype D] [Fintype E] (r : Raw J A I (Site Y U W) D)
    (s : Raw J B I (Site Y U W) E) (K : ℝ)
    (d : Draw J I Z → U × U → W × W → Bool)

def failedTest₀ (j : J) (a : A) (i k : I) (z : Pair Z U W) : ℝ :=
  b.failure₀ r K d ((j,i,k,z.1),a,z.2.1) z.2.2

def failedTest₁ (j : J) (t : B) (i k : I) (z : Pair Z U W) : ℝ :=
  b.failure₁ s K d ((j,i,k,z.1),t,z.2.2) z.2.1

variable [Fintype I] [DecidableEq I]

private theorem reorder {X Q H : Type} [Fintype H] [Fintype X] [Fintype Q]
    (α : J → H → ℝ) (F : Draw J I Z → H → X → ℝ) (G : Draw J I Z → Q → ℝ)
    (g : Kept J I Z H X → Q → ℝ) :
    (∑ c, kept b.draw α F c * ∑ q, G c.1 q * g c q) =
      ∑ j, b.w j * ∑ a, α j a *
        ((∑ i, ∑ k, if i = k then 0 else ∑ z, ∑ x, ∑ q,
          b.core.pair j i k z * F (j,i,k,z) a x * G (j,i,k,z) q * g ((j,i,k,z),a,x) q) /
          ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))) := by
  let f := fun y : Kept J I Z H X × Q =>
    kept b.draw α F y.1 * (G y.1.1 y.2 * g y.1 y.2)
  have he : (∑ y, f y) = ∑ y, f (order.symm y) :=
    Fintype.sum_equiv order f _ fun y => by simp
  rw [Fintype.sum_prod_type] at he
  simp only [Finset.mul_sum]
  refine he.trans ?_
  simp only [Fintype.sum_prod_type, f, order, Equiv.coe_fn_symm_mk, kept,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : i = k
  · simp [draw, e]
  simp only [draw, ite_eq_right e, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem error₀_eq : b.error₀ r K d =
    ∑ j, b.w j * ∑ a, b.first.hist j a *
      ((∑ i, ∑ k, if i = k then 0 else
        ∑ z, b.onePair₀ j a i k z * b.failedTest₀ r K d j a i k z) /
        ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))) := by
  unfold error₀
  rw [reorder]
  simp only [Fintype.sum_prod_type, onePair₀, BankCoupling.pair, Bank.after, Bank.before,
    failedTest₀]

theorem error₁_eq : b.error₁ s K d =
    ∑ j, b.w j * ∑ t, b.second.hist j t *
      ((∑ i, ∑ k, if i = k then 0 else
        ∑ z, b.onePair₁ j t i k z * b.failedTest₁ s K d j t i k z) /
        ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))) := by
  unfold error₁
  rw [reorder]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (b.w j * ·)
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  split
  · rfl
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  simp only [Bank.after, Bank.before, onePair₁, BankCoupling.pair, failedTest₁]
  ring

end UniversalClique.Disjoint.Plan
