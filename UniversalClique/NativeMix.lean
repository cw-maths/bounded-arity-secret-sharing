module

public import UniversalClique.NativeKeyArray
public import UniversalClique.MixChannel

/-!
# Retaining the two independent indices inside a sampled channel

Suppose that every component channel has the same first output law.
Choosing a component uniformly and keeping its two indices therefore
gives the tagged grid law used in the native array estimate. The second
output may have arbitrary dependence on the component and first output.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open RelativeEntropy FiniteScore Finset
open scoped Classical

variable {I Ω X P : Type} {R : ℕ} {A : I × Grid.Assignment 1 R P → Type}

def label (j : I × Grid.Assignment 1 R P) (y : Ω × X) : Sample (I × Ω) P R × X :=
  (((j.1,y.1),j.2),y.2)

variable [Fintype Ω] [Fintype X]

def attachIndex (K : ∀ j, A j → Ω × X → ℝ) (j : I × Grid.Assignment 1 R P) (a : A j) :=
  marginal (K j a) (label j)

theorem attachIndex_nn (K : ∀ j, A j → Ω × X → ℝ) (hk : ∀ j a y, 0 ≤ K j a y) :
    ∀ j a y, 0 ≤ attachIndex K j a y :=
  fun j a => marginal_nonneg (hk j a) _

variable [Fintype I] [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem attachIndex_sum (K : ∀ j, A j → Ω × X → ℝ) (hk : ∀ j a, ∑ y, K j a y = 1) :
    ∀ j a, ∑ y, attachIndex K j a y = 1 :=
  fun j a => (ArmRepair.total (K j a) (label j)).trans (hk j a)

variable [∀ j, Fintype (A j)]

omit [DecidableEq P] in
private theorem component_test (q : ∀ j, A j → ℝ) (K : ∀ j, A j → Ω × X → ℝ)
    (j : I × Grid.Assignment 1 R P) (g : Sample (I × Ω) P R × X → ℝ) :
    (∑ y, push (attachIndex K j) (q j) y * g y) =
      ∑ y, push (K j) (q j) y * g (label j y) := by
  rw [push_test, push_test]
  refine sum_congr rfl fun a _ => congrArg (q j a * ·) ?_
  exact marginal_sum (K j a) (label j) g

theorem mix_native (q : ∀ j, A j → ℝ) (K : ∀ j, A j → Ω × X → ℝ) (p : Ω → ℝ)
    (h : ∀ j, marginal (push (K j) (q j)) Prod.fst = p) :
    marginal (mix (fun _ => (Fintype.card (I × Grid.Assignment 1 R P) : ℝ)⁻¹)
      (attachIndex K) q) Prod.fst = Grid.uniform 1 R P (tagged p) := by
  funext z
  rcases z with ⟨⟨i,w⟩,e⟩
  let g (y : Sample (I × Ω) P R × X) : ℝ := if y.1 = ((i,w),e) then 1 else 0
  have hm (r : Sample (I × Ω) P R × X → ℝ) :
      marginal r Prod.fst ((i,w),e) = ∑ y, r y * g y := by
    simp only [marginal,g,mul_ite,mul_one,mul_zero]
    refine sum_congr rfl fun x _ => ?_
    by_cases he : x.1 = ((i,w),e) <;> simp [he]
  rw [hm]
  simp only [mix, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,component_test]
  rw [sum_eq_single (i,e)]
  · have hw := congrFun (h (i,e)) w
    simp only [g,label,Prod.mk.injEq,true_and,and_true,mul_ite,mul_one,mul_zero]
    rw [show (∑ y, if y.1 = w then push (K (i,e)) (q (i,e)) y else 0) = p w from hw]
    simp only [Grid.uniform,tagged,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,div_eq_mul_inv]
    ring
  · rintro ⟨a,b⟩ _ hn
    have hne (y : Ω × X) : (label (a,b) y).1 ≠ ((i,w),e) := by
      intro he
      exact hn (Prod.ext (congrArg (fun t => t.1.1) he) (congrArg (fun t => t.2) he))
    simp [g,hne]
  simp

omit [DecidableEq P] in
/-- A view with identical laws in every component remains private after
mixing, even when that view uses the attached indices. -/
theorem mix_project {Y : Type} (q q' : ∀ j, A j → ℝ) (K : ∀ j, A j → Ω × X → ℝ)
    (g : Sample (I × Ω) P R × X → Y)
    (h : ∀ j, marginal (push (K j) (q j)) (g ∘ label j) =
      marginal (push (K j) (q' j)) (g ∘ label j)) :
    marginal (mix (fun _ => (Fintype.card (I × Grid.Assignment 1 R P) : ℝ)⁻¹)
      (attachIndex K) q) g = marginal (mix
        (fun _ => (Fintype.card (I × Grid.Assignment 1 R P) : ℝ)⁻¹) (attachIndex K) q') g := by
  funext z
  let t (y : Sample (I × Ω) P R × X) : ℝ := if g y = z then 1 else 0
  have hm (r : Sample (I × Ω) P R × X → ℝ) :
      marginal r g z = ∑ y, r y * t y := by
    simp only [marginal,t,mul_ite,mul_one,mul_zero]
  rw [hm,hm]
  simp only [mix, sum_mul, mul_assoc]
  rw [sum_comm,eq_comm,sum_comm]
  simp only [← mul_sum,component_test]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  simpa only [marginal,Function.comp_apply,t,mul_ite,mul_one,mul_zero] using congrFun (h j).symm z

end UniversalClique.Native
