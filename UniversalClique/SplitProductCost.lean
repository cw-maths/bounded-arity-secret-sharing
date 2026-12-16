module

public import UniversalClique.SplitProduct
public import UniversalClique.SplitRatioCost

/-!
# Cost of both changes from the product law

The independent message contributes no divergence in the native change.
Replacing its conditional law by the one given the outside keys adds
the message cost. The two terms involve the selected keys only.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset RelativeEntropy FiniteScore
open scoped Classical

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (T B : Finset (Fin k))

theorem messageProduct_native_test (g : (T → X) × X × (B → X) → ℝ) :
    (∑ a, v.messageProduct T B a * g (a.1,a.2.2)) =
      ∑ z, weights v.keyLaw z * g (splitKeys T B z) := by
  let f := fun y : (T → X) × X × (B → X) =>
    ∑ m, v.messageKernel T y.2.1 m * g y
  have he := marginal_sum (weights v.keyLaw) (splitKeys T B) f
  rw [v.splitKeys_marginal] at he
  refine Eq.trans (Eq.trans ?_ he) ?_
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := T → X) (α₂ := X × (B → X))]
    refine sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [f,messageProduct,mul_sum,mul_assoc]
  refine sum_congr rfl fun z _ => ?_
  rcases (weights_nn v.keyLaw z).eq_or_lt with hz|hz
  · simp [← hz]
  have hh := marginal_pos (weights_nn v.keyLaw) hz Prod.fst
  rw [weights_map,keyLaw,PMF.map_comp] at hh
  unfold f
  rw [← sum_mul,v.messageKernel_sum T (splitKeys T B z).2.1 hh,one_mul]

theorem comparison_native_test (g : (T → X) × X × (B → X) → ℝ) :
    (∑ a, v.comparison T B a * g (a.1,a.2.2)) =
      ∑ z, weights v.keyLaw z * g (splitKeys T B z) := by
  rw [← marginal_sum (v.comparison T B) (fun a => (a.1,a.2.2)) g,
    comparison,split_first _ (v.original_nn T B),← v.splitKeys_marginal,marginal_sum]

theorem splitLikelihood_kl (hp : v.Marginals p) :
    kl (v.messageProduct T B) (v.tripleProduct p T B) =
      kl (marginal (weights v.keyLaw) (observe (T ∪ B)))
        (marginal (v.reference p) (observe (T ∪ B))) := by
  let g y := Real.log (v.splitLikelihood p T B y)
  refine Eq.trans (Eq.trans ?_ (v.messageProduct_native_test T B g)) ?_
  · refine sum_congr rfl fun a _ => ?_
    rcases (v.messageProduct_nn T B a).eq_or_lt with ha|ha
    · simp [← ha]
    have hd := v.tripleProduct_dom p T B hp a ha
    rw [v.messageProduct_factor p T B hp,mul_div_cancel_left₀ _ hd.ne']
  simp only [g,splitLikelihood_eq]
  exact (marginal_sum (weights v.keyLaw) (observe (T ∪ B)) (fun y =>
    Real.log (marginal (weights v.keyLaw) (observe (T ∪ B)) y /
      marginal (v.reference p) (observe (T ∪ B)) y))).symm

theorem splitLikelihood_cost (hp : v.Marginals p) {C : ℝ} (hc : 0 ≤ C)
    (hw : v.setup.Within C) :
    kl (v.messageProduct T B) (v.tripleProduct p T B) ≤ C * ((T ∪ B).card : ℝ)^2 := by
  rw [v.splitLikelihood_kl p T B hp]
  exact v.reference_kl hc hw hp _

theorem comparison_product_kl (hp : v.Marginals p) :
    kl (v.comparison T B) (v.tripleProduct p T B) =
      kl (v.messageProduct T B) (v.tripleProduct p T B) +
        kl (v.comparison T B) (v.messageProduct T B) := by
  let g y := Real.log (v.splitLikelihood p T B y)
  have he : kl (v.messageProduct T B) (v.tripleProduct p T B) =
      ∑ a, v.comparison T B a * g (a.1,a.2.2) := by
    rw [v.comparison_native_test,v.splitLikelihood_kl p T B hp]
    simp only [g,splitLikelihood_eq]
    exact marginal_sum (weights v.keyLaw) (observe (T ∪ B)) (fun y =>
      Real.log (marginal (weights v.keyLaw) (observe (T ∪ B)) y /
        marginal (v.reference p) (observe (T ∪ B)) y))
  rw [he,kl,kl,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (split_nn _ (v.original_nn T B) a).eq_or_lt with ha|ha
  · change 0 = v.comparison T B a at ha
    simp [← ha]
  change 0 < v.comparison T B a at ha
  have hm := v.messageProduct_dom T B a ha
  have hr := v.tripleProduct_dom p T B hp a hm
  have hx : g (a.1,a.2.2) = Real.log (v.messageProduct T B a / v.tripleProduct p T B a) := by
    rw [v.messageProduct_factor p T B hp,mul_div_cancel_left₀ _ hr.ne']
  rw [hx,Real.log_div ha.ne' hr.ne',Real.log_div hm.ne' hr.ne',Real.log_div ha.ne' hm.ne']
  ring

theorem comparison_product_cost (hp : v.Marginals p) {C : ℝ} (hc : 0 ≤ C)
    (hw : v.setup.Within C) (ht : 2 ≤ T.card) :
    kl (v.comparison T B) (v.tripleProduct p T B) ≤
      C * ((T ∪ B).card : ℝ)^2 + Real.log 2 * (C * B.card) := by
  rw [v.comparison_product_kl p T B hp]
  exact add_le_add (v.splitLikelihood_cost p T B hp hc hw) (v.msgRatio_cost T B hw ht)

end UniversalClique.FiniteSetup
