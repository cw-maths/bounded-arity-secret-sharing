module

public import UniversalClique.ArmComplete

/-!
# Joint errors of conditional edge predictions

Keep the other observations fixed when testing an edge or one of its
arms. Repairing both arms is paid for in the original joint law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω X A H : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype H]

theorem triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  rw [tv,tv,tv,← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => abs_sub_le _ _ _) (by norm_num)

theorem contract (p q : X → ℝ) (f : X → A) :
    tv (marginal p f) (marginal q f) ≤ tv p q := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← total (fun i => |p i - q i|) f]
  refine sum_le_sum fun a _ => ?_
  rw [marginal,marginal,marginal,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases he : f i = a <;> simp [he]

def attach (w : H → ℝ) (k : H → X → ℝ) (z : X × H) := w z.2 * k z.2 z.1

def err (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (k : H → X → ℝ) :=
  tv (marginal p (fun z => (x z,h z))) (attach (marginal p h) k)

theorem attach_tv (w : H → ℝ) (hw : ∀ t, 0 ≤ w t) (k l : H → X → ℝ) :
    tv (attach w k) (attach w l) = ∑ t, w t * tv (k t) (l t) := by
  rw [tv,Fintype.sum_prod_type,sum_comm]
  simp only [attach, ← mul_sub,abs_mul,abs_of_nonneg (hw _),tv,div_eq_mul_inv,← mul_sum,
    sum_mul,mul_assoc]

omit [Fintype A] in
theorem attach_project (w : H → ℝ) (k : H → X → ℝ) (g : X → A) :
    marginal (attach w k) (fun z => (g z.1,z.2)) =
      attach w (fun t => marginal (k t) g) := by
  funext z
  rw [marginal,Fintype.sum_prod_type,attach,marginal,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rcases z with ⟨a,t⟩
  by_cases hx : g x = a <;> simp [hx,attach]

theorem err_project (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (k : H → X → ℝ)
    (g : X → A) : err p (g ∘ x) h (fun t => marginal (k t) g) ≤ err p x h k := by
  let f := fun z : X × H => (g z.1,z.2)
  have he : marginal (marginal p (fun z => (x z,h z))) f =
      marginal p (fun z => (g (x z),h z)) :=
    funext (@marginal_comp Ω (X × H) (A × H) _ _ (Classical.typeDecidableEq _) p _ f)
  have H' := contract (marginal p (fun z => (x z,h z))) (attach (marginal p h) k) f
  rw [he,show marginal (attach (marginal p h) k) f = _ from attach_project _ _ g] at H'
  exact H'

theorem arm_cost (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (k : H → X → ℝ)
    (g : X → A) (a : H → A → ℝ) (hp : ∀ z, 0 ≤ p z) :
    (∑ t, marginal p h t * tv (marginal (k t) g) (a t)) ≤
      err p x h k + err p (g ∘ x) h a := by
  rw [← attach_tv (marginal p h) (marginal_nonneg hp h) (fun t => marginal (k t) g) a]
  refine (triangle _ (marginal p (fun z => (g (x z),h z))) _).trans (add_le_add ?_ le_rfl)
  have hsym (u v : A × H → ℝ) : tv u v = tv v u := by simp only [tv,abs_sub_comm]
  rw [hsym]
  exact err_project p x h k g

variable {L : Type} [Fintype L]

theorem repaired_error (p : Ω → ℝ) (x : Ω → A × A × L) (h : Ω → H)
    (k l : H → A × A × L → ℝ) (a b : H → A → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hc : ∀ t, tv (k t) (l t) ≤ tv (marginal (k t) Prod.fst) (a t) +
      tv (marginal (k t) (fun z => z.2.1)) (b t)) :
    err p x h l ≤ 3 * err p x h k + err p (fun z => (x z).1) h a +
      err p (fun z => (x z).2.1) h b := by
  refine (triangle _ (attach (marginal p h) k) _).trans ?_
  rw [attach_tv _ (marginal_nonneg hp h)]
  have hh := sum_le_sum (s := univ) fun t _ =>
    mul_le_mul_of_nonneg_left (hc t) (marginal_nonneg hp h t)
  simp only [mul_add,sum_add_distrib] at hh
  have h₁ := arm_cost p x h k Prod.fst a hp
  have h₂ := arm_cost p x h k (fun z => z.2.1) b hp
  change err p x h k + _ ≤ _
  simp only [Function.comp_def] at h₁ h₂
  linarith only [hh,h₁,h₂]

theorem change_edge (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (k : H → X → ℝ)
    (hp1 : ∑ z, p z = 1) (hk : ∀ t, ∑ a, k t a = 1)
    (f : X × H → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (∑ z, p z * f (x z,h z)) ≤
      (∑ z, p z * ∑ a, k (h z) a * f (a,h z)) + err p x h k := by
  have hq : ∑ z, attach (marginal p h) k z = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [attach,← mul_sum,hk,mul_one,total,hp1]
  have H' := change_test (marginal p (fun z => (x z,h z))) _ f ((total _ _).trans hp1) hq hf
  rw [marginal_sum,Fintype.sum_prod_type,sum_comm,one_mul] at H'
  simp only [attach,mul_assoc,← mul_sum] at H'
  rw [marginal_sum] at H'
  exact H'

end UniversalClique.ArmRepair
