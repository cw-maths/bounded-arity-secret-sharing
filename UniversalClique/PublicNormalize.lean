module

public import UniversalClique.LocalChannel
public import UniversalClique.ChannelExtraction

/-!
# Normalizing the public output of a common channel

Restrict to the common positive support. Off support a deterministic
fallback keeps the postprocessing kernel total on every input.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset hiding attach
open ArrayModel Selective RelativeEntropy FiniteScore ArmRepair MergeUpper
open scoped Classical

namespace OutsideChannel

variable {k m : ℕ} {J U Ω : Type} [Fintype J] [Fintype U] [Fintype Ω]
    (a : OutsideChannel k m U J Ω) (v : FiniteSetup k U)

private theorem mix_law (p : ∀ j, FiniteSetup.Triple (a.T j) (a.B j) U → ℝ)
    (hp : ∀ j, Law (p j)) : Law (mix a.w a.K p) := by
  constructor
  · intro z
    exact sum_nonneg fun j _ => mul_nonneg (a.nn j) (push_nn _ _ (a.knn j) (hp j).nn z)
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,push_sum _ _ (a.knorm _) (hp _).norm,mul_one,a.norm]

theorem laws {C δ : ℝ} (hm : 2 ≤ m) (ha : v.Accurate δ) (hw : v.setup.Within C) :
    Law (a.refLaw v) ∧ ∀ s, Law (a.law v s) := by
  have h (j) := v.outside_comparison ha hw (hm.trans_eq (a.size j).symm) (a.disj j)
  exact ⟨a.mix_law _ (fun j => ⟨(h j).ref_nn,(h j).ref_sum⟩),
    fun s => a.mix_law _ (fun j => ⟨(h j).nn s,(h j).norm s⟩)⟩

end OutsideChannel

namespace PublicNormalize

variable {W Z : Type} [Fintype W] [Fintype Z] (r : W → ℝ)

abbrev Support (r : W → ℝ) := {w // 0 < r w}

theorem support_sum (hr : Law r) (f : W → ℝ) (hf : ∀ w, r w = 0 → f w = 0) :
    (∑ w : Support r, f w.val) = ∑ w, f w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => 0 < r w) f]
  exact (add_zero _).symm.trans (congrArg (_ + ·) (sum_eq_zero fun w _ =>
    hf _ (le_antisymm (not_lt.mp w.property) (hr.nn _))).symm)

def restrict (u : Support r) (z : W × Z) (y : Support r × Z) : ℝ :=
  if ((if h : 0 < r z.1 then (⟨z.1,h⟩ : Support r) else u),z.2) = y then 1 else 0

omit [Fintype W] in
theorem row_zero (p : W × Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hs : ∀ w, ∑ z, p (w,z) = r w) (w : W) (hw : r w = 0) (z : Z) : p (w,z) = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun t _ => hp (w,t))).mp ((hs w).trans hw) z (mem_univ _)

theorem restrict_law (u : Support r) (z : W × Z) : Law (restrict r u z) := by
  constructor
  · intro y
    unfold restrict
    split <;> split <;> norm_num
  simp [restrict]

theorem restrict_push (u : Support r) (p : W × Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hs : ∀ w, ∑ z, p (w,z) = r w) (hr : Law r) (y : Support r × Z) :
    push (restrict r u) p y = r y.1 * (p (y.1,y.2) / r y.1) := by
  rw [mul_div_cancel₀ _ y.1.property.ne',push,Fintype.sum_prod_type,sum_eq_single y.1.val]
  · rcases y with ⟨⟨w,h⟩,z⟩
    simp [restrict,h,mul_ite]
  · intro w _ hw
    by_cases h : 0 < r w
    · have e : (⟨w,h⟩ : Support r) ≠ y.1 := fun hc => hw (congrArg Subtype.val hc)
      rcases y with ⟨v,z⟩
      simp [restrict,h,show (⟨w,h⟩ : Support r) ≠ v from e]
    simp [row_zero r p hp hs w (le_antisymm (not_lt.mp h) (hr.nn _))]
  simp

theorem weighted_tv (hr : Law r) (p b : W × Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hs : ∀ w, ∑ z, p (w,z) = r w) :
    (∑ w : Support r, r w * tv (fun z => p (w,z) / r w) (fun z => b (w,z))) =
      tv p (fun z => r z.1 * b z) := by
  conv_rhs => rw [tv,Fintype.sum_prod_type,sum_div]
  let f := fun w => (∑ z, |p (w,z) - r w * b (w,z)|) / 2
  have h (w) (hw : r w = 0) : f w = 0 := by simp [f,hw,row_zero r p hp hs w hw]
  refine Eq.trans ?_ (support_sum r hr f h)
  refine sum_congr rfl fun w _ => ?_
  simp only [tv,f,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← abs_of_pos w.property,← abs_mul]
  simp [abs_of_pos w.property,mul_sub,mul_div_cancel₀ _ w.property.ne']

end PublicNormalize
end UniversalClique
