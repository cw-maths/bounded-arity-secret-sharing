module

public import UniversalClique.SplitRatio
public import UniversalClique.NativeKeyTable

/-!
# The two factors of the split reference relative to the product law

Draw the public value and message together and the keys independently
given the public value. The native likelihood restores the joint key
marginal on the targets and outsiders. The remaining density depends on
the public value, message and outside keys alone.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset RelativeEntropy FiniteScore
open scoped Classical

variable {k : ℕ} {X : Type}

def splitKeys (T B : Finset (Fin k)) (z : X × (Fin k → X)) :
    (T → X) × X × (B → X) := ((fun i => z.2 i.val),z.1,fun i => z.2 i.val)

variable [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (T B : Finset (Fin k))

def tripleProduct (a : Triple T B X) : ℝ :=
  marginal (v.reference p) (splitKeys T B) (a.1,a.2.2) * v.messageKernel T a.2.2.1 a.2.1

def splitLikelihood (y : (T → X) × X × (B → X)) : ℝ :=
  marginal (weights v.keyLaw) (splitKeys T B) y / marginal (v.reference p) (splitKeys T B) y

theorem reference_nn (hp : v.Marginals p) (z : X × (Fin k → X)) :
    0 ≤ v.reference p z :=
  mul_nonneg (weights_nn _ _) (prod_nonneg fun _ _ => hp.nonneg _ _ _)

theorem reference_dom (hp : v.Marginals p) (z : X × (Fin k → X))
    (hz : 0 < weights v.keyLaw z) : 0 < v.reference p z :=
  product_dom _ _ _ (weights_nn v.keyLaw) (weights_nn _) hp.nonneg
    (congrFun (weights_map v.keyLaw Prod.fst)) hp.joint z hz

theorem tripleProduct_nn (hp : v.Marginals p) (a : Triple T B X) :
    0 ≤ v.tripleProduct p T B a :=
  mul_nonneg (marginal_nonneg (v.reference_nn p hp) _ _) (v.messageKernel_nn _ _ _)

theorem splitLikelihood_nn (hp : v.Marginals p) (y : (T → X) × X × (B → X)) :
    0 ≤ v.splitLikelihood p T B y :=
  div_nonneg (marginal_nonneg (weights_nn _) _ _)
    (marginal_nonneg (v.reference_nn p hp) _ _)

theorem splitKeys_marginal :
    marginal (weights v.keyLaw) (splitKeys T B) =
      marginal (v.original T B) (fun t => (t.1,t.2.2)) := by
  unfold keyLaw original withBit
  simp only [weights_map,PMF.map_comp]
  rfl

theorem messageProduct_factor (hp : v.Marginals p) (a : Triple T B X) :
    v.messageProduct T B a = v.tripleProduct p T B a * v.splitLikelihood p T B (a.1,a.2.2) := by
  rw [messageProduct,← v.splitKeys_marginal,tripleProduct,splitLikelihood,mul_right_comm]
  by_cases hz : marginal (v.reference p) (splitKeys T B) (a.1,a.2.2) = 0
  · rw [marginal_zero_of_zero (weights_nn _) (v.reference_nn p hp) (v.reference_dom p hp)
      _ _ hz,hz,zero_mul,zero_mul,zero_mul]
  rw [mul_div_cancel₀ _ hz]

theorem tripleProduct_dom (hp : v.Marginals p) (a : Triple T B X)
    (ha : 0 < v.messageProduct T B a) : 0 < v.tripleProduct p T B a := by
  rw [v.messageProduct_factor p T B hp] at ha
  exact pos_of_mul_pos_left ha (v.splitLikelihood_nn p T B hp _)

theorem comparison_factor (hp : v.Marginals p) (a : Triple T B X) :
    v.comparison T B a = v.tripleProduct p T B a * v.splitLikelihood p T B (a.1,a.2.2) *
      v.msgRatio T B a.2 := by
  rw [v.comparison_ratio,v.messageProduct_factor p T B hp]

omit [Fintype X] in
theorem splitKeys_eq (x y : X × (Fin k → X)) :
    splitKeys T B x = splitKeys T B y ↔ observe (T ∪ B) x = observe (T ∪ B) y := by
  rw [observe_eq]
  constructor
  · intro h
    refine ⟨congrArg (fun t => t.2.1) h,?_⟩
    intro i hi
    rcases mem_union.mp hi with ht|hb
    · exact congrFun (congrArg Prod.fst h) ⟨i,ht⟩
    exact congrFun (congrArg (fun t => t.2.2) h) ⟨i,hb⟩
  rintro ⟨he,h⟩
  exact Prod.ext (funext fun i => h i.val (mem_union_left B i.property))
    (Prod.ext he (funext fun i => h i.val (mem_union_right T i.property)))

theorem splitKeys_observe (q : X × (Fin k → X) → ℝ) (z : X × (Fin k → X)) :
    marginal q (splitKeys T B) (splitKeys T B z) =
      marginal q (observe (T ∪ B)) (observe (T ∪ B) z) := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : splitKeys T B x = splitKeys T B z
  · rw [ite_eq_left h,ite_eq_left ((splitKeys_eq T B x z).mp h)]
  rw [ite_eq_right h,ite_eq_right (mt (splitKeys_eq T B x z).mpr h)]

theorem splitLikelihood_eq (z : X × (Fin k → X)) :
    v.splitLikelihood p T B (splitKeys T B z) =
      ratio (v.reference p) (weights v.keyLaw) (observe (T ∪ B)) z := by
  rw [splitLikelihood,splitKeys_observe,splitKeys_observe,ratio]

theorem splitLikelihood_sample {n d : ℕ} (s : Sample n d k) (A : Finset (Role n d))
    (h : A.map s = T ∪ B) (z : X × (Fin k → X)) :
    v.splitLikelihood p T B (splitKeys T B z) = v.likelihood n d p A (s,z) := by
  rw [splitLikelihood_eq,likelihood_ratio,h]

theorem tripleProduct_test (g : Triple T B X → ℝ) :
    (∑ a, v.tripleProduct p T B a * g a) =
      ∑ z, v.reference p z * ∑ m, v.messageKernel T z.1 m *
        g ((splitKeys T B z).1,m,(splitKeys T B z).2) := by
  let f := fun u : (T → X) × X × (B → X) =>
    ∑ m, v.messageKernel T u.2.1 m * g (u.1,m,u.2)
  refine Eq.trans ?_ (marginal_sum (v.reference p) (splitKeys T B) f)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := T → X) (α₂ := X × (B → X))]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [f,tripleProduct,mul_sum,mul_assoc]

theorem tripleProduct_sum (hp : v.Marginals p) : ∑ a, v.tripleProduct p T B a = 1 := by
  have h := v.tripleProduct_test p T B (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine Eq.trans ?_ (product_sum (weights (v.keyLaw.map Prod.fst)) p hp.norm (weights_sum _))
  refine sum_congr rfl fun z _ => ?_
  have he : weights (v.keyLaw.map Prod.fst) z.1 = weights (v.law.map (fun w => w.2.1)) z.1 := by
    rw [keyLaw,PMF.map_comp]
    rfl
  rcases (weights_nn (v.keyLaw.map Prod.fst) z.1).eq_or_lt with hz|hz
  · simp only [reference,product,← hz,zero_mul]
  rw [v.messageKernel_sum T _ (hz.trans_eq he),mul_one]
  rfl

end UniversalClique.FiniteSetup
