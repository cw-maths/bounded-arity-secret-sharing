module

public import UniversalClique.ArmTrim

/-!
# Completing a trimmed edge

The two arm deficits and the discarded label law have equal mass.
Use a product of the three deficits to restore this mass. This keeps
the label marginal, including when the edge was already exact.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {A L : Type} [Fintype A] [Fintype L]

theorem fill (a b : A → ℝ) (c : L → ℝ) (t : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ l, 0 ≤ c l)
    (ha1 : ∑ i, a i = t) (hb1 : ∑ j, b j = t) (hc1 : ∑ l, c l = t) :
    ∃ w : A × A × L → ℝ, (∀ z, 0 ≤ w z) ∧ marginal w Prod.fst = a ∧
      marginal w (fun z => z.2.1) = b ∧ marginal w (fun z => z.2.2) = c := by
  by_cases ht : t = 0
  · rw [ht] at ha1 hb1 hc1
    have hz {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
        (hs : ∑ x, p x = 0) (x : X) : p x = 0 :=
      le_antisymm ((single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)).trans_eq hs) (hp x)
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_,?_⟩
    · funext i
      simp [marginal,hz a ha ha1]
    · funext i
      simp [marginal,hz b hb hb1]
    funext l
    simp [marginal,hz c hc hc1]
  let w := fun z : A × A × L => a z.1 * (b z.2.1 * c z.2.2) / (t*t)
  refine ⟨w,fun z => div_nonneg (mul_nonneg (ha _) (mul_nonneg (hb _) (hc _)))
    (mul_self_nonneg t),?_,?_,?_⟩
  · funext i
    rw [marginal,Fintype.sum_prod_type]
    simp only [w,Fintype.sum_prod_type,← ite_sum_zero,div_eq_mul_inv,← mul_sum,hc1,← sum_mul,hb1]
    simp only [sum_ite_eq',mem_univ,ite_true]
    field_simp
  · funext j
    rw [marginal,Fintype.sum_prod_type]
    simp only [w,Fintype.sum_prod_type,← ite_sum_zero,div_eq_mul_inv,← mul_sum,hc1,
      sum_ite_eq',mem_univ,ite_true,← sum_mul,ha1]
    field_simp
  funext l
  rw [marginal,Fintype.sum_prod_type]
  simp only [w,Fintype.sum_prod_type,sum_ite_eq',mem_univ,ite_true,div_eq_mul_inv,← mul_sum,
    ← sum_mul,hb1,ha1]
  field_simp

variable {X B : Type} [Fintype X]

theorem restore (r w : X → ℝ) (f : X → B) (q : B → ℝ)
    (hw : marginal w f = fun i => q i - marginal r f i) :
    marginal (fun x => r x + w x) f = q := by
  funext i
  have he := congrFun hw i
  change marginal w f i = q i - marginal r f i at he
  calc
    _ = marginal r f i + marginal w f i := by
      rw [marginal,marginal,marginal,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    _ = _ := by rw [he,add_sub_cancel]

/-- Both arm equalities hold exactly. The third marginal is preserved and
the TV bound has no dependence on any of the three alphabet sizes. -/
theorem repair_edge (p : A × A × L → ℝ) (a b : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb1 : ∑ i, b i = 1) :
    ∃ q : A × A × L → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      marginal q Prod.fst = a ∧ marginal q (fun z => z.2.1) = b ∧
      marginal q (fun z => z.2.2) = marginal p (fun z => z.2.2) ∧
      tv p q ≤ tv (marginal p Prod.fst) a + tv (marginal p (fun z => z.2.1)) b := by
  let g := fun z : A × A × L => z.2.1
  let h := fun z : A × A × L => z.2.2
  obtain ⟨r,hr,hrp,hra,hrb,ht⟩ := trim_both p Prod.fst g a b hp hp1 ha ha1 hb hb1
  obtain ⟨w,hw,hwa,hwb,hwc⟩ := fill
    (fun i => a i - marginal r Prod.fst i) (fun i => b i - marginal r g i)
    (fun i => marginal p h i - marginal r h i) (1 - ∑ x, r x)
    (fun i => sub_nonneg.mpr (hra i)) (fun i => sub_nonneg.mpr (hrb i))
    (fun i => sub_nonneg.mpr (push_le hrp h i))
    (by rw [sum_sub_distrib,ha1,total]) (by rw [sum_sub_distrib,hb1,total])
    (by rw [sum_sub_distrib,total,total,hp1])
  have hf := restore r w Prod.fst a hwa
  have hq : ∑ x, (r x + w x) = 1 := by rw [← total _ Prod.fst,hf,ha1]
  exact ⟨fun x => r x + w x,fun x => add_nonneg (hr x) (hw x),hq,hf,
    restore r w g b hwb,restore r w h _ hwc,
    (tv_of_common hp1 hq hrp (fun x => le_add_of_nonneg_right (hw x))).trans ht⟩

end UniversalClique.ArmRepair
