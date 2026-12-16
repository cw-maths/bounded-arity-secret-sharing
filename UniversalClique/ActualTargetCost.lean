module

public import UniversalClique.SplitProductCost
public import UniversalClique.SplitReplicaTilt

/-!
# Actual branch tests without outside zero keys

Use the second marginal of the split with the targets themselves
as conditioning keys. This recovers the original joint message and
target law. No disjointness or privacy assertion is used for that
auxiliary split. The divergence cost therefore counts just the targets,
even when the actual channel retains many additional zero keys.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset RelativeEntropy FiniteScore
open scoped Classical

private theorem clipped_test {A : Type} [Fintype A] {q p : A → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (hd : ∀ a, 0 < q a → 0 < p a)
    (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1) {K : ℝ} (hK : 1 < K)
    (f : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    (∑ a, q a * f a) ≤ (kl q p + 1) / Real.log K + K * ∑ a, p a * f a := by
  refine le_trans ?_ (add_le_add_left (clipping_loss hq hp hd hq1 hp1 hK) _)
  rw [← hq1,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := sub_nonneg.mpr (retained_le (K := K) (hq a) (hp a))
  have h' := mul_le_mul_of_nonneg_left (min_le_left K (q a / p a)) (hp a)
  linarith only [mul_le_mul_of_nonneg_left (hf a).2 h,
    mul_le_mul_of_nonneg_right h' (hf a).1]

variable {k t : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (T B : Finset (Fin k))

private theorem actual_targets (s : Bool) (f : X × X × (T → X) → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a, v.actual T B s a * f (a.2.1,a.2.2.1,a.1)) ≤
      2 * ∑ a, v.comparison T T a * f a.2 := by
  have h (a : Triple T B X) : v.actual T B s a ≤ 2 * v.original T B a := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold original marginal
    refine le_trans ?_ (single_le_sum (f := fun z =>
      @ite ℝ (dropBit z = a) (Classical.propDecidable _) (v.withBit T B z) 0)
      (fun z _ => by split <;> [exact weights_nn _ _; exact le_rfl])
      (mem_univ (a.1,(s,a.2.1),a.2.2)))
    simp [dropBit]
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (hf _)) ?_
  simp only [mul_assoc,← mul_sum]
  apply le_of_eq
  apply congrArg ((2 : ℝ) * ·)
  rw [← marginal_sum (v.comparison T T) Prod.snd f,comparison,
    split_second _ (v.original_nn T T),marginal_sum]
  unfold original withBit
  rw [marginal_sum,marginal_sum,← weights_map,← weights_map,marginal_sum,marginal_sum]
  rfl

def targetCost (C : ℝ) (n : ℕ) := C * (n : ℝ)^2 + Real.log 2 * (C * n)

/-- Tests may use every positive probe and all target keys simultaneously. -/
theorem actual_target_cost (hp : v.Marginals p) {C K : ℝ} (hc : 0 ≤ C)
    (hw : v.setup.Within C) (ht : 2 ≤ T.card) (hK : 1 < K) (s : Bool)
    (F : (T → X) → X → X → Probes k t X → ℝ) (hF : ∀ y m z g,
      0 ≤ F y m z g ∧ F y m z g ≤ 1) :
    (∑ a, v.actual T B s a * ∑ g, probeMass p a.2.2.1 g * F a.1 a.2.1 a.2.2.1 g) ≤
      2 * ((targetCost C T.card + 1) / Real.log K + K *
        ∑ y, v.repProduct p T (t+1) y *
          F (repTriple T T y).1 y.1.2 y.1.1 (repProbes y)) := by
  let f := fun a : X × X × (T → X) =>
    ∑ g, probeMass p a.2.1 g * F a.2.2 a.1 a.2.1 g
  have hf (a) : 0 ≤ f a ∧ f a ≤ 1 := by
    have hn (g : Probes k t X) : 0 ≤ probeMass p a.2.1 g :=
      prod_nonneg fun _ _ => prod_nonneg fun _ _ => hp.nonneg _ _ _
    refine ⟨sum_nonneg fun g _ => mul_nonneg (hn g) (hF _ _ _ _).1,?_⟩
    refine (sum_le_sum fun g _ => mul_le_of_le_one_right (hn g) (hF _ _ _ _).2).trans_eq ?_
    exact ArmProduct.prod_sum (p := fun b (_ : Fin (t+1)) (r : Fin k → X) => ∏ i, p b i (r i))
      (fun b _ => ArmProduct.prod_sum hp.norm b) a.2.1
  refine (v.actual_targets T B s f (fun a => (hf a).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcost := v.comparison_product_cost p T T hp hc hw ht
  rw [union_idempotent] at hcost
  have hq : ∀ a, 0 ≤ v.comparison T T a := split_nn _ (v.original_nn T T)
  have hq1 : ∑ a, v.comparison T T a = 1 := split_sum _ (v.original_nn T T) (v.original_sum T T)
  refine (clipped_test hq (v.tripleProduct_nn p T T hp)
    (fun a ha => v.tripleProduct_dom p T T hp a (v.messageProduct_dom T T a ha))
    hq1 (v.tripleProduct_sum p T T hp) hK (fun a => f a.2) (fun a => hf _)).trans ?_
  refine add_le_add (div_le_div_of_nonneg_right (add_le_add_left hcost 1)
    (Real.log_pos hK).le) (le_of_eq (congrArg (K * ·) ?_))
  exact (v.repProduct_joint_test p T T (t+1)
    (fun a g => F a.2.2.2 a.2.1 a.2.2.1 g)).symm

end UniversalClique.FiniteSetup
