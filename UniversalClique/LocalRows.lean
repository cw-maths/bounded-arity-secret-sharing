module

public import UniversalClique.PublicExtract

/-!
# Public rows of the actual channel
-/

@[expose] public section
noncomputable section

namespace UniversalClique.LocalDraw

open Finset hiding attach
open ArrayModel Selective RelativeEntropy FiniteScore ArmRepair MergeUpper
open scoped Classical

variable {m : ℕ} {V A L X H Y W Ω : Type} [Fintype Y] [Fintype X] [Fintype H]
    [Fintype V] [Fintype A] [Fintype L] [Fintype W] [Fintype Ω]
    (d : W → LocalDraw m V A L X H Y)

local notation "Raw" => Outcome m V A L
local notation "Input" => Answers m Y × Raw
local notation "Full" => Outcome m (V × (X → Y)) A (L × (H → Bool))

variable (z : Ω → Outcome m V A L) (p : Ω → W) (R : Ω → Answers m Y → ℝ)
    (μ : Ω → ℝ)

def row (w : W) : Input → ℝ :=
  marginal (fun u : Answers m Y × Ω => if p u.2 = w then attach μ R u else 0) (fun u => (u.1,z u.2))

def send (x : Ω) := push (fun u => emitPublic d (u,z x,p x)) (R x)

omit [Fintype W] in
theorem send_row (w : W) (t : Full) :
    push (send d z p R) μ (w,t) = push (d w).emit (row z p R μ w) t := by
  conv_rhs =>
    rw [push,row,marginal_sum _ _ (fun u => (d w).emit u t),Fintype.sum_prod_type,sum_comm]
  rw [push]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : p x = w <;> simp [send,push,emitPublic,e,attach,mul_sum,mul_assoc]

omit [Fintype W] in
theorem send_sum (hR : ∀ a, Law (R a)) (w : W) :
    ∑ t, push (send d z p R) μ (w,t) = marginal μ p w := by
  simp_rw [send_row]
  rw [push_sum_eq, row,total,Fintype.sum_prod_type,sum_comm,marginal]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a = w <;> simp [h,attach,← mul_sum,(hR a).norm]
where
  push_sum_eq (w : W) (r : Input → ℝ) : ∑ t, push (d w).emit r t = ∑ u, r u := by
    simp only [push]
    rw [sum_comm]
    simp only [← mul_sum,((d w).emit_law _).norm,mul_one]

def jointView (i : Fin m) (u : Answers m Y × Ω) := (p u.2,(z u.2).1 i,u.1.2 i)

omit [Fintype W] in
theorem row_view (i : Fin m) (w : W) (c : ℝ) (v : Y × Site m V A) :
    marginal (fun t => row z p R μ w t / c) (view i) v =
      marginal (attach μ R) (jointView z p i) (w,v.2,v.1) / c := by
  have he : marginal (row z p R μ w) (view i) v =
      marginal (attach μ R) (jointView z p i) (w,v.2,v.1) := by
    rw [show marginal (row z p R μ w) (view i) v = _ from
      @marginal_comp (Answers m Y × Ω) Input (Y × Site m V A) _ _ (Classical.typeDecidableEq _)
        (fun u => if p u.2 = w then attach μ R u else 0) (fun u => (u.1,z u.2)) (view i) v]
    apply sum_congr rfl
    intro u _
    rcases v with ⟨y,r⟩
    by_cases e : p u.2 = w <;> simp [jointView,view,e,and_comm]
  rw [← he]
  simp only [marginal,sum_div,ite_div,zero_div]

omit [Fintype W] in
theorem send_private (ν : Bool → Ω → ℝ)
    (h : ∀ i, marginal (attach (ν false) R) (jointView z p i) =
      marginal (attach (ν true) R) (jointView z p i)) (w : W) (c : ℝ) :
    (tests (d w).decoder).privacy (fun s t => push (send d z p R) (ν s) (w,t) / c) = 0 := by
  have he (s) : (fun t => push (send d z p R) (ν s) (w,t) / c) =
      push (d w).emit (fun u => row z p R (ν s) w u / c) := by
    funext t
    rw [send_row]
    simp only [push,sum_div,div_mul_eq_mul_div]
  rw [funext he]
  exact (d w).privacy _ fun i => funext fun v => by rw [row_view,row_view,h i]

theorem send_error (hm : 2 ≤ m) (hμ : ∀ x, 0 ≤ μ x) (hR : ∀ a, Law (R a)) (s : Bool) :
    (∑ w, (tests (d w).decoder).error (fun t => push (send d z p R) μ (w,t)) s) ≤
      ∑ a, μ a * ∑ u, R a u * (if u.1 = fun _ => s then 0 else 1) := by
  have hr (w : W) (u) : 0 ≤ row z p R μ w u := by
    apply marginal_nonneg
    intro a
    split
    · exact mul_nonneg (hμ _) ((hR _).nn _)
    exact le_rfl
  simp_rw [send_row]
  refine (sum_le_sum fun w _ => (d w).error hm _ (hr w) s).trans_eq ?_
  simp only [row,marginal_sum]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [attach,failure,mul_assoc,mul_sum]

end UniversalClique.LocalDraw
