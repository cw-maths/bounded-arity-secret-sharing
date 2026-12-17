module

public import UniversalClique.PrivateTable

/-!
# Adding independent private randomness to an array

Vertex seeds are included in the vertex before sampling any arms.
Label seeds are independent given the two vertices. Neither changes
an arm marginal, including at vertices of zero weight.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open Finset Selective RelativeEntropy FiniteScore
open scoped Classical

variable {m : ℕ} {V A L S T : Type}

abbrev Seeds (m : ℕ) (S T : Type) := (Fin m × Fin m → T) × (Fin m → S)

def withSeeds (z : Outcome m V A L) (t : Seeds m S T) : Outcome m (V × S) A (L × T) :=
  (fun i => (((z.1 i).1,t.2 i),(z.1 i).2),fun e => (z.2 e,t.1 e))

namespace Kernels

variable [Fintype V] [Fintype A] [Fintype L] [Fintype S] [Fintype T]
    (b : Kernels m V A L)
    (p : Fin m → S → ℝ) (q : Fin m × Fin m → T → ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ e, Law (q e))

def more (d : A × A × L → ℝ) (r : T → ℝ) (e : A × A × L × T) :=
  d (e.1,e.2.1,e.2.2.1) * r e.2.2.2

private theorem more_test (d : A × A × L → ℝ) (r : T → ℝ) (hr : Law r)
    (f : A × A × L → ℝ) :
    (∑ e, more d r e * f (e.1,e.2.1,e.2.2.1)) = ∑ e, d e * f e := by
  simp only [Fintype.sum_prod_type,more,← sum_mul,← mul_sum,hr.norm,mul_one]

def seeded : Kernels m (V × S) A (L × T) where
  dummy := b.dummy
  w i v := b.w i v.1 * p i v.2
  p i k v := b.p i k v.1
  e e v u := more (b.e e v.1 u.1) (q e)
  w_nn i v := mul_nonneg (b.w_nn _ _) ((hp i).nn _)
  w_sum i := by simp only [Fintype.sum_prod_type,← mul_sum,(hp i).norm,mul_one,b.w_sum]
  p_nn i k v := b.p_nn i k v.1
  p_sum i k v := b.p_sum i k v.1
  e_nn e v u y := mul_nonneg (b.e_nn _ _ _ _) ((hq e).nn _)
  e_sum e v u := by
    simpa only [mul_one,b.e_sum] using more_test (b.e e v.1 u.1) (q e) (hq e) (fun _ => 1)
  first i k h v u := by
    rw [← b.first i k h v.1 u.1]
    funext a
    simpa only [marginal,mul_ite,mul_one,mul_zero] using
      more_test (b.e (i,k) v.1 u.1) _ (hq _) (fun e => if e.1 = a then 1 else 0)
  second i k h v u := by
    rw [← b.second i k h v.1 u.1]
    funext a
    simpa only [marginal,mul_ite,mul_one,mul_zero] using
      more_test (b.e (i,k) v.1 u.1) _ (hq _) (fun e => if e.2.1 = a then 1 else 0)

private def splitEdge : (A × A × L × T) ≃ (A × A × L) × T where
  toFun e := ((e.1,e.2.1,e.2.2.1),e.2.2.2)
  invFun z := (z.1.1,z.1.2.1,z.1.2.2,z.2)
  left_inv _ := rfl
  right_inv _ := rfl

def seedLaw (t : Seeds m S T) := independent p t.2 * independent q t.1

theorem seeded_test (f : Outcome m (V × S) A (L × T) → ℝ) :
    (∑ z, (b.seeded p q hp hq).law z * f z) =
      ∑ z, b.law z * ∑ t, seedLaw p q t * f (withSeeds z t) := by
  rw [law_test,law_test]
  let ev := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => V) (fun _ => S)
  let ey := (Equiv.piCongrRight fun _ : Fin m × Fin m =>
    splitEdge (A := A) (L := L) (T := T)).trans
      (Equiv.arrowProdEquivProdArrow _ (fun _ => A × A × L) (fun _ => T))
  rw [← ev.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  simp only [Fintype.sum_prod_type (α₁ := Fin m × Fin m → T),mul_sum]
  conv_lhs =>
    arg 2
    ext s
    rw [← ey.symm.sum_comp,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun t _ => ?_
  change (∏ i, b.w i (v i) * p i (s i)) *
    ((∏ e, b.edges v e (y e) * q e (t e)) * f (withSeeds (b.draw v y) (t,s))) = _
  rw [prod_mul_distrib,prod_mul_distrib]
  unfold vertices seedLaw independent
  ring

theorem seeded_law :
    push (fun z => marginal (seedLaw p q) (withSeeds (V := V) (A := A) (L := L) z)) b.law =
      (b.seeded p q hp hq).law := by
  suffices H : ∀ f : Outcome m (V × S) A (L × T) → ℝ, (∑ z, push (fun z => marginal (seedLaw p q) (withSeeds z)) b.law z * f z) =
      ∑ z, (b.seeded p q hp hq).law z * f z by
    funext z
    simpa using H (fun w => if w = z then 1 else 0)
  intro f
  rw [push_test,seeded_test]
  exact sum_congr rfl fun z _ => congrArg (b.law z * ·) (marginal_sum _ _ _)

end Kernels
end UniversalClique.ArrayModel
