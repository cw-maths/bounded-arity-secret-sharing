module

public import UniversalClique.FibreProjection
public import UniversalClique.KeyProduct
public import UniversalClique.ProductRestriction

/-!
# Synthetic probes under a conditional product of key laws

At a fixed public value, restriction to a block of coordinates is a
rectangular event. On this event the remaining ordinary coordinates
can be exchanged between two independent draws, leaving the test of
the block and synthetic probes unchanged. The weight of the public
value cancels in the conditional expectation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy
open scoped Classical

variable {I W X : Type} [Fintype W] [Fintype X] [Fintype I] [DecidableEq I]

private def matchesOn (S : Finset I) (x y : I → X) := ∀ i ∈ S, x i = y i

private theorem tag_sum (r : W → ℝ) (p : W → I → X → ℝ) (S : Finset I)
    (g : W × (I → X) → ℝ) (z : W × (I → X)) :
    marginal (fun u => product r p u * g u) (observe S) (observe S z) =
      r z.1 * ∑ y, (∏ i, p z.1 i (y i)) * (if matchesOn S y z.2 then g (z.1,y) else 0) := by
  rw [marginal,Fintype.sum_prod_type,sum_eq_single z.1]
  · rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : matchesOn S y z.2
    · have h : observe S (z.1,y) = observe S z := (observe_eq _ _ _).mpr ⟨rfl,he⟩
      simp only [h, ite_true, ite_eq_left he, product, mul_assoc]
    · have h : observe S (z.1,y) ≠ observe S z := fun e => he ((observe_eq _ _ _).mp e).2
      simp only [ite_eq_right h, ite_eq_right he, mul_zero]
  · intro w _ hw
    refine sum_eq_zero fun y _ => ?_
    simp [observe_eq, hw]
  · simp

private theorem tag_mass (r : W → ℝ) (p : W → I → X → ℝ) (S : Finset I)
    (z : W × (I → X)) :
    marginal (product r p) (observe S) (observe S z) =
      r z.1 * ∑ y, (∏ i, p z.1 i (y i)) * (if matchesOn S y z.2 then (1 : ℝ) else 0) := by
  simpa only [mul_one] using tag_sum r p S (fun _ => 1) z

/-- Conditional on the tag and S, observing T adds nothing to the
prediction of a B-test when all of its coordinates in T lie in S. -/
theorem product_project (r : W → ℝ) (p : W → I → X → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x)
    (S T B : Finset I) (hst : S ⊆ T) (htb : ∀ i ∈ T, i ∈ B → i ∈ S)
    (g : W × (I → X) → ℝ) (hg : Reads (observe B) g)
    (z : W × (I → X)) (hz : 0 < product r p z) :
    pred (product r p) g (observe T) z = pred (product r p) g (observe S) z := by
  have hpos (U : Finset I) : 0 < marginal (product r p) (observe U) (observe U z) :=
    marginal_pos (q := product r p) (fun _ => mul_nonneg (hr _) (prod_nonneg fun _ _ => hp _ _ _)) hz _
  let f (x : I → X) := g (z.1,x)
  let b (x : I → X) := if matchesOn T x z.2 then (1 : ℝ) else 0
  have swap := ArrayModel.swap_product_of (p z.1) (fun x => matchesOn S x z.2)
    (fun i => i ∉ T) f b
    (fun x y _ hy i hi => by simpa only [ite_eq_right (not_not.mpr (hst hi))] using hy i hi)
    (fun x y hx hy => by
      apply hg
      refine (observe_eq B _ _).mpr ⟨rfl,?_⟩
      intro i hi
      by_cases ht : i ∈ T
      · have hs := htb i ht hi
        exact (ite_eq_right (not_not.mpr ht)).trans ((hy i hs).trans (hx i hs).symm)
      exact ite_eq_left ht)
    (fun x y _ _ => by
      have he : matchesOn T (fun i => if i ∉ T then x i else y i) z.2 ↔ matchesOn T y z.2 := by
        unfold matchesOn
        exact forall_congr' fun i => forall_congr' fun hi => by simp only [ite_eq_right (not_not.mpr hi)]
      simp only [b, he])
  have hj (x : I → X) : (if matchesOn S x z.2 then f x * b x else 0) =
      (if matchesOn T x z.2 then f x else 0) := by
    by_cases h : matchesOn T x z.2
    · have hs : matchesOn S x z.2 := fun i hi => h i (hst hi)
      simp [hs,h,b]
    simp [h,b]
  have hb (x : I → X) : (if matchesOn S x z.2 then b x else 0) =
      (if matchesOn T x z.2 then (1 : ℝ) else 0) := by
    by_cases h : matchesOn T x z.2
    · have hs : matchesOn S x z.2 := fun i hi => h i (hst hi)
      simp [hs,h,b]
    simp [h,b]
  simp only [hj,hb] at swap
  rw [pred,pred,Pool.mean,Pool.mean,div_eq_div_iff (hpos T).ne' (hpos S).ne',
    tag_sum,tag_sum,tag_mass,tag_mass,mul_mul_mul_comm,mul_mul_mul_comm (r z.1) _ (r z.1)]
  exact congrArg ((r z.1 * r z.1) * ·) swap

/-- Under the conditional product, a test depending on S has the same
prediction from T as from the intersection of S and T. -/
theorem product_pred (r : W → ℝ) (p : W → I → X → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x)
    (S T U : Finset I) (he : S ∩ T = U) (g : W × (I → X) → ℝ)
    (hg : Reads (observe S) g) (z : W × (I → X)) (hz : 0 < product r p z) :
    pred (product r p) g (observe T) z = pred (product r p) g (observe U) z := by
  subst U
  exact product_project r p hr hp _ _ _ inter_subset_right
    (fun _ ht hs => mem_inter.mpr ⟨hs,ht⟩) g hg z hz

/-- Revealing the ordinary roles outside U preserves the conditional
law of every test of U and the synthetic probes. -/
theorem product_probes {n D : ℕ} (r : W → ℝ) (p : W → Role n D → X → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x) :
    IndependentProbes (product r p) observe := by
  intro U g hg z hz
  refine product_project r p hr hp _ _ _ ?_ ?_ g hg z hz
  · exact map_subset_map.mpr (subset_univ U)
  intro j hj hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp hj
  exact mem_map.mpr ⟨i,(mem_filter.mp hb).2 i rfl,rfl⟩

end UniversalClique.FiniteScore
