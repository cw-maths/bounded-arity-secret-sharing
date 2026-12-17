module

public import UniversalClique.PublicNormalize

/-!
# Constructing a public table from unnormalized rows
-/

@[expose] public section
noncomputable section

namespace UniversalClique.PublicNormalize

open Finset hiding attach
open ArrayModel Selective RelativeEntropy FiniteScore ArmRepair MergeUpper HistoryChain.Records
open scoped Classical

variable {k m : ℕ} {J U W V A L : Type} [Fintype J] [Fintype U] [Fintype W]
  [Fintype V] [Fintype A] [Fintype L]

local notation "Z" => Outcome m V A L

theorem scale_error (d : ArrayModel.Decoder m V A L) (p : Z → ℝ) (c : ℝ) (s : Bool) :
    (tests d).error (fun z => p z / c) s = (tests d).error p s / c := by
  unfold Tests.error
  rw [div_right_comm _ _ c]
  simp only [Tests.loss,sum_div,div_mul_eq_mul_div,ite_div,zero_div]

theorem extracts (a : OutsideChannel k m U J (W × Z)) (v : FiniteSetup k U)
    {C δ ε η : ℝ} (hm : 2 ≤ m) (ha : v.Accurate δ) (hw : v.setup.Within C)
    (b : W → Kernels m V A L) (d : W → ArrayModel.Decoder m V A L)
    (r : W → ℝ) (hr : Law r)
    (hs : ∀ w, ∑ z, a.refLaw v (w,z) = r w)
    (ht : ∀ s w, ∑ z, a.law v s (w,z) = r w)
    (hp : ∀ w, (tests (d w)).privacy (fun s z => a.law v s (w,z) / r w) = 0)
    (he : ∀ s, (∑ w, (tests (d w)).error (fun z => a.law v s (w,z)) s) ≤ ε/8)
    (hd : tv (a.refLaw v) (fun z => r z.1 * (b z.1).law z.2) ≤ η/4) :
    v.Extracts m ε η := by
  obtain ⟨hn,hq⟩ := a.laws v hm ha hw
  obtain ⟨w,_,hw'⟩ := exists_ne_zero_of_sum_ne_zero (hr.norm.trans_ne one_ne_zero)
  let u : Support r := ⟨w,(hr.nn w).lt_of_ne hw'.symm⟩
  let t : PublicTable m (Support r) V A L := {
    r := fun y => r y
    p := fun y z => a.refLaw v (y,z) / r y
    q := fun s y z => a.law v s (y,z) / r y
    b := fun y => b y
    d := fun y => d y
    hr := fun y => y.property
    hr1 := (support_sum r hr r (fun _ h => h)).trans hr.norm
    hp := fun y z => div_nonneg (hn.nn _) y.property.le
    hp1 := fun y => by rw [← sum_div,hs,div_self y.property.ne']
    hq := fun s y z => div_nonneg ((hq s).nn _) y.property.le
    hq1 := fun s y => by rw [← sum_div,ht,div_self y.property.ne'] }
  refine ⟨J,Support r,V,A,L,_,_,_,_,_,a.post (restrict r u) (restrict_law r u),t,?_,?_,?_⟩
  · constructor
    · intro y
      exact (hp y).trans_le (by norm_num)
    · have bound (s : Bool) :
          (∑ y, t.r y * (tests (t.d y)).error (t.q s y) s) ≤ ε/8 := by
        refine le_trans ?_ (he s)
        let f := fun w => (tests (d w)).error (fun z => a.law v s (w,z)) s
        have hf (w) (h : r w = 0) : f w = 0 := by
          simp [f,Tests.error,Tests.loss,row_zero r _ (hq s).nn (ht s) w h]
        refine le_of_eq (Eq.trans ?_ (support_sum r hr f hf))
        apply sum_congr rfl
        intro y _
        exact (scale_error (d y) (fun z => a.law v s (y,z)) (r y) s ▸
          mul_div_cancel₀ (f y) y.property.ne' : r y * (tests (d y)).error
            (fun z => a.law v s (y,z) / r y) s = f y)
      simp only [mul_add,sum_add_distrib]
      linarith only [bound false,bound true]
    · exact (weighted_tv r hr _ (fun z => (b z.1).law z.2) hn.nn hs).trans_le hd
  · rw [OutsideChannel.post_ref]
    exact funext (restrict_push r u _ hn.nn hs hr)
  · intro s
    rw [OutsideChannel.post_law]
    exact funext (restrict_push r u _ (hq s).nn (ht s) hr)

end UniversalClique.PublicNormalize
