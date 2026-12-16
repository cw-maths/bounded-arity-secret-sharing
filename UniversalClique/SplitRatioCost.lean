module

public import UniversalClique.SplitRatio
public import UniversalClique.MixtureCost
public import UniversalClique.ClippingLoss

/-!
# Uniform integrability of the outside-message change

The KL cost of replacing the independent message by the message
given the actual outside keys equals their conditional mutual information.
It is at most the outside-key count times the setup price in nats.
Neither the target-key alphabet nor the message alphabet enters the
resulting bound on the mass lost by clipping the density.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open RelativeEntropy FiniteScore Finset
open scoped Classical

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X) (T B : Finset (Fin k))

theorem outsideMessage_projection :
    marginal (v.comparison T B) (fun t => (t.2.2.2,t.2.1,t.2.2.1)) =
      v.outsideMessage T B := by
  let f := fun u : X × X × (B → X) => (u.2.2,u.1,u.2.1)
  have h : marginal (marginal (v.comparison T B) Prod.snd) f =
      marginal (v.comparison T B) (fun t => (t.2.2.2,t.2.1,t.2.2.1)) :=
    funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) (v.comparison T B) Prod.snd f)
  rw [← h,comparison,split_second _ (v.original_nn T B)]
  unfold original withBit
  rw [weights_map,weights_map,weights_map,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  rfl

theorem msgRatio_kl :
    kl (v.comparison T B) (v.messageProduct T B) =
      Real.log 2 * cmi v.law (targets B) (message T) (fun w => w.2.1) := by
  let q := v.outsideMessage T B
  let f := fun t : Triple T B X => (t.2.2.2,t.2.1,t.2.2.1)
  let g := fun y => Real.log (q y / splitLaw q y)
  have he := marginal_sum (v.comparison T B) f g
  unfold f at he
  rw [v.outsideMessage_projection] at he
  refine Eq.trans ?_ (split_cost v.law (targets B) (message T) (fun w => w.2.1))
  change _ = ∑ y, v.outsideMessage T B y * g y
  rw [he]
  refine sum_congr rfl fun t _ => ?_
  rcases (show 0 ≤ v.comparison T B t from split_nn _ (v.original_nn T B) _).eq_or_lt with h|h
  · simp [← h]
  have hp := v.messageProduct_dom T B t h
  rw [v.comparison_ratio T B t,mul_div_cancel_left₀ _ hp.ne']
  rfl

theorem msgRatio_cost {C : ℝ} (hw : v.setup.Within C) (ht : 2 ≤ T.card) :
    kl (v.comparison T B) (v.messageProduct T B) ≤ Real.log 2 * (C * B.card) := by
  rw [v.msgRatio_kl]
  apply mul_le_mul_of_nonneg_left _ BoundedArity.log_two_pos.le
  refine le_trans (le_of_eq ?_) (v.setup.joint_message_bound hw ht B ∅ (disjoint_empty_right _))
  apply cmi_of_same_fibers _ v.setup.entropyFinite
  · intro a b; rfl
  · intro a b; rfl
  intro a b
  simp only [Setup.givenKeys,Prod.mk.injEq,Deal.view_eq_iff,notMem_empty,IsEmpty.forall_iff,
    implies_true,and_true]
  rfl

theorem msgRatio_clip {C : ℝ} (hw : v.setup.Within C) (ht : 2 ≤ T.card) {K : ℝ} (hK : 1 < K) :
    (∑ a, |v.comparison T B a - v.messageProduct T B a * min K (v.msgRatio T B a.2)|) ≤
      (Real.log 2 * (C * B.card) + 1) / Real.log K := by
  have hq : ∀ a, 0 ≤ v.comparison T B a := split_nn _ (v.original_nn T B)
  have h1 : ∑ a, v.comparison T B a = 1 := split_sum _ (v.original_nn T B) (v.original_sum T B)
  have hp := v.messageProduct_nn T B
  have h := clipping_loss hq hp (v.messageProduct_dom T B) h1 (v.messageProduct_sum T B) hK
  refine le_trans ?_ (h.trans (div_le_div_of_nonneg_right
    (add_le_add_left (v.msgRatio_cost T B hw ht) 1) (Real.log_pos hK).le))
  rw [← h1,← sum_sub_distrib]
  refine sum_le_sum fun a _ => le_of_eq ?_
  rcases (hp a).eq_or_lt with ha|ha
  · simp only [v.comparison_ratio T B a,← ha,zero_mul,sub_zero,abs_zero]
  rw [v.comparison_ratio T B a,mul_div_cancel_left₀ _ ha.ne']
  exact abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le))

end UniversalClique.FiniteSetup
