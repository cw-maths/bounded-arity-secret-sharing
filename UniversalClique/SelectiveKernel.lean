module

public import UniversalClique.EdgeError
public import UniversalClique.FiniteChannel
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Selective replacement of independent outputs

Project fine outputs to a smaller alphabet. Where the projected law
differs too much from the desired law, draw from the latter instead.
The bound holds pointwise in the parent observation, even when the
replacement event is frequent under the comparison measure.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Selective

open Finset MergeUpper RelativeEntropy FiniteScore ArmRepair
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

structure Law (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  norm : ∑ x, p x = 1

def independent (p : I → X → ℝ) (x : I → X) := ∏ i, p i (x i)

theorem independent_law (p : I → X → ℝ) (hp : ∀ i, Law (p i)) : Law (independent p) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (hp i).nn _,?_⟩
  unfold independent
  rw [← Fintype.prod_sum (κ := fun _ : I => X) p]
  simp only [(hp _).norm,prod_const_one]

omit [Fintype I] in
private theorem prod_loss (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    1 - ∏ i ∈ s, w i ≤ ∑ i ∈ s, (1 - w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h : ∏ j ∈ s, w j ≤ 1 :=
      prod_le_one₀ (fun j _ => (hw j).1) (fun j _ => (hw j).2)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr h)]

theorem independent_tv (p q : I → X → ℝ) (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) :
    tv (independent p) (independent q) ≤ ∑ i, tv (p i) (q i) := by
  let r (i : I) (x : X) := min (p i x) (q i x)
  have hr (i x) : 0 ≤ r i x := le_min ((hp i).nn x) ((hq i).nn x)
  have hm (i) : 0 ≤ ∑ x, r i x ∧ ∑ x, r i x ≤ 1 :=
    ⟨sum_nonneg fun _ _ => hr _ _,
      (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (hp i).norm⟩
  refine (tv_of_common (r := independent r) (independent_law p hp).norm
    (independent_law q hq).norm
    (fun x => prod_le_prod₀ (fun _ _ => hr _ _) (fun _ _ => min_le_left _ _))
    (fun x => prod_le_prod₀ (fun _ _ => hr _ _) (fun _ _ => min_le_right _ _))).trans ?_
  unfold independent
  rw [← Fintype.prod_sum (κ := fun _ : I => X) r]
  exact (prod_loss univ _ hm).trans_eq
    (sum_congr rfl fun i _ => overlap _ _ (hp i).norm (hq i).norm)

def redraw (p : X → ℝ) (q : Y → ℝ) (f : X → Y) (τ : ℝ) (force : Prop) (x : X) (y : Y) :=
  if force ∨ τ < tv (marginal p f) q then q y else if f x = y then 1 else 0

theorem redraw_law (p : X → ℝ) (q : Y → ℝ) (f : X → Y) (τ : ℝ) (force : Prop)
    (hq : Law q) (x : X) : Law (redraw p q f τ force x) := by
  by_cases h : force ∨ τ < tv (marginal p f) q
  · simpa only [show redraw p q f τ force x = q by funext y; simp [redraw,h]] using hq
  constructor
  · intro y
    simp only [redraw,ite_eq_right h]
    split <;> norm_num
  simp [redraw,h]

theorem redraw_tv (p : X → ℝ) (q : Y → ℝ) (f : X → Y) (τ : ℝ) (force : Prop)
    (hp : Law p) (hτ : 0 ≤ τ) : tv (push (redraw p q f τ force) p) q ≤ τ := by
  by_cases h : force ∨ τ < tv (marginal p f) q
  · have he : push (redraw p q f τ force) p = q := by
      funext y
      simp only [push,redraw,ite_eq_left h,← sum_mul,hp.norm,one_mul]
    simpa [he,tv] using hτ
  have he : push (redraw p q f τ force) p = marginal p f := by
    funext y
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : f x = y <;> simp [redraw,h,hx]
  rw [he]
  exact le_of_not_gt fun ht => h (.inr ht)

def layer (p : I → X → ℝ) (q : I → Y → ℝ) (f : I → X → Y)
    (τ : ℝ) (force : I → Prop) (x : I → X) :=
  independent (fun i => redraw (p i) (q i) (f i) τ (force i) (x i))

theorem layer_law (p : I → X → ℝ) (q : I → Y → ℝ) (f : I → X → Y)
    (τ : ℝ) (force : I → Prop) (hq : ∀ i, Law (q i)) (x : I → X) :
    Law (layer p q f τ force x) :=
  independent_law _ fun i => redraw_law _ _ _ _ _ (hq i) _

theorem layer_tv (p : I → X → ℝ) (q : I → Y → ℝ) (f : I → X → Y)
    (τ : ℝ) (force : I → Prop) (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) (hτ : 0 ≤ τ) :
    tv (push (layer p q f τ force) (independent p)) (independent q) ≤
      Fintype.card I * τ := by
  let K i := redraw (p i) (q i) (f i) τ (force i)
  let r i := push (K i) (p i)
  have hr (i) : Law (r i) :=
    ⟨push_nn _ _ (fun x => (redraw_law _ _ _ _ _ (hq i) x).nn) (hp i).nn,
     push_sum _ _ (fun x => (redraw_law _ _ _ _ _ (hq i) x).norm) (hp i).norm⟩
  have he : push (layer p q f τ force) (independent p) = independent r := by
    funext y
    unfold independent r push
    rw [Fintype.prod_sum (κ := fun _ : I => X) (fun i x => p i x * K i x (y i))]
    exact sum_congr rfl fun x _ => (prod_mul_distrib).symm
  rw [he]
  refine (independent_tv r q hr hq).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun i _ => redraw_tv _ _ _ _ _ (hp i) hτ

end UniversalClique.Selective
