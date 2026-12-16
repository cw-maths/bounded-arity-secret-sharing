module

public import UniversalClique.ActualTargetCost
public import UniversalClique.NativeDecoderProbesLaw

/-!
# Comparing local observations of the native channel with product replicas

Keep both injections, all targets, the public value, the message and
all positive probes. Omit the outside zero keys. The same product law
and the same bound work for every legal outside depth and both bits.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy FiniteSetup
open scoped Classical

variable {k n d D R t : ℕ} {P E X : Type} (f : Slots n D ↪ Slots 1 R)

abbrev TargetData (k t : ℕ) (X P E : Type) :=
  Σ j : Selection P E k R, (selected f j → X) × X × X × Probes k t X

def targetData (y : Experiment k t R X P E × X) : TargetData f k t X P E :=
  ⟨(y.1.1.1,y.1.2), (fun i => y.1.1.2.1.2 i.val), y.2, y.1.1.2.1.1, y.1.1.2.2⟩

def productData (y : Selection P E k R × SplitSpace k (t+1) X) : TargetData f k t X P E :=
  ⟨y.1, (fun i => y.2.2 i.val none),y.2.1.2,y.2.1.1,repProbes y.2⟩

variable [Fintype X] [Fintype P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)

def targetProduct (t : ℕ) (P E : Type) [Fintype P] [Fintype E] : TargetData f k t X P E → ℝ :=
  marginal (fun y : Selection P E k R × SplitSpace k (t+1) X =>
    (Fintype.card (Selection P E k R) : ℝ)⁻¹ * v.repProduct p (selected f y.1) (t+1) y.2)
    (productData f)

theorem targetProduct_test (F : TargetData f k t X P E → ℝ) :
    (∑ z, targetProduct f v p t P E z * F z) =
      ∑ j : Selection P E k R, (Fintype.card (Selection P E k R) : ℝ)⁻¹ *
        ∑ y, v.repProduct p (selected f j) (t+1) y * F (productData f (j,y)) := by
  rw [targetProduct,marginal_sum,Fintype.sum_prod_type]
  simp only [mul_assoc,mul_sum]

variable (t : ℕ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)

include hp in
theorem targetProduct_nn (z : TargetData f k t X P E) : 0 ≤ targetProduct f v p t P E z := by
  unfold targetProduct
  refine marginal_nonneg ?_ _ z
  intro y
  exact mul_nonneg (by positivity) (Replica.product_nn (v.repLatent (selected f y.1))
    (fun w => p w.1) (v.repLatent_nn _) (fun _ => hp.nonneg _) y.2)

include hp hP hk in
theorem targetProduct_sum : ∑ z, targetProduct f v p t P E z = 1 := by
  have hn := selection_nonempty hP hk
  have he (T : Finset (Fin k)) : ∑ y, v.repProduct p T (t+1) y = 1 :=
    Replica.product_sum _ _ (v.repLatent_sum T) (fun _ => hp.norm _)
  have h := targetProduct_test f v p (t := t) (P := P) (E := E) (fun _ => 1)
  simp only [mul_one,he,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.trans (mul_inv_cancel₀ (by positivity))

variable (hd : d ≤ R) (hf : Placed d f) (l : ℕ)

/-- A single comparison for arbitrary tests, including joint failure
events for a whole family of sites and pairs. -/
theorem channel_target_cost {C K δ : ℝ} (hc : 0 ≤ C) (hw : v.setup.Within C)
    (ha : v.Accurate δ) (hn : 2 ≤ n) (hK : 1 < K) (s : Bool)
    (F : TargetData f k t X P E → ℝ) (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) :
    (∑ y, (channel v p t hp hP hk hd f hf l).law v s y * F (targetData f y)) ≤
      2 * ((targetCost C n + 1) / Real.log K + K *
        ∑ z, targetProduct f v p t P E z * F z) := by
  let G := fun (j : Selection P E k R) (a : Inputs hd f l X j) (g : Probes k t X) =>
    F ⟨j,a.1,a.2.1,a.2.2.1,g⟩
  refine le_trans (channel_actual_test hd f l v p t hp hP hk hf ha s G).le ?_
  let w := (Fintype.card (Selection P E k R) : ℝ)⁻¹
  have w1 : ∑ _ : Selection P E k R, w = 1 := (channel v p t hp hP hk hd f hf l).norm
  let b := (targetCost C n + 1) / Real.log K
  let r (j : Selection P E k R) :=
    ∑ y, v.repProduct p (selected f j) (t+1) y * F (productData f (j,y))
  rw [targetProduct_test]
  refine le_trans (b := ∑ j, w * (2 * (b + K * r j))) ?_ ?_
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hj : (selected f j).card = n := clique_card j.1 f j.2
    have h := v.actual_target_cost p (selected f j) (outsiders hd f l j) hp hc hw
      (hn.trans_eq hj.symm) hK s (t := t) (fun a m z g => F ⟨j,a,m,z,g⟩)
      (fun _ _ _ _ => hF _)
    rw [hj] at h
    exact h
  change _ ≤ 2 * (b + K * ∑ j, w * r j)
  simp_rw [show ∀ j, w * (2 * (b + K * r j)) = w * (2*b) + 2*K*(w*r j) by intro j; ring]
  rw [sum_add_distrib,← sum_mul,w1,← mul_sum]
  exact le_of_eq (by ring)

end UniversalClique.Native
