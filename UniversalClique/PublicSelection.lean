module

public import UniversalClique.PublicTable

/-!
# Simultaneous selection of the public value

Both branch divergences and decoder errors are evaluated at one public
value. The reference at that value is close to the specified kernel law.
-/

@[expose] public section

namespace UniversalClique.PublicTable

open ArrayModel MergeUpper RelativeEntropy FiniteScore Finset
open HistoryChain.Records

variable {m : ℕ} {W V A L : Type} [Fintype W] [Fintype V] [Fintype A] [Fintype L]
    (a : PublicTable m W V A L)

theorem error_nn (hm : 2 ≤ m) (w : W) (s : Bool) :
    0 ≤ (tests (a.d w)).error (a.q s w) s := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun k _ => ?_)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
  split
  · exact le_rfl
  · exact sum_nonneg fun z _ => mul_nonneg (a.hq s w z) (by split <;> norm_num)

theorem conditional_dom (hd : ∀ s z, 0 < a.joint s z → 0 < a.jointRef z)
    (s : Bool) (w : W) (z : Outcome m V A L) (hz : 0 < a.q s w z) : 0 < a.p w z :=
  pos_of_mul_pos_right (hd s (w,z) (mul_pos (a.hr w) hz)) (a.hr w).le

theorem select {C ε η : ℝ} (hm : 2 ≤ m) (hc : 0 < C) (hε : 0 < ε) (hη : 0 < η)
    (hf : a.Fits ε η) (hd : ∀ s z, 0 < a.joint s z → 0 < a.jointRef z)
    (hcost : kl (a.joint false) a.jointRef + kl (a.joint true) a.jointRef ≤ C * m) :
    Approximation m (4*C) ε η := by
  let cost (w : W) := kl (a.q false w) (a.p w) + kl (a.q true w) (a.p w)
  let loss (w : W) := (tests (a.d w)).error (a.q false w) false +
    (tests (a.d w)).error (a.q true w) true
  let dist (w : W) := tv (a.p w) (a.b w).law
  have hkl (w : W) (s : Bool) : 0 ≤ kl (a.q s w) (a.p w) :=
    kl_nonneg (a.hq s w) (a.hp w) (a.conditional_dom hd s w) (a.hq1 s w) (a.hp1 w)
  have hprice : (∑ w, a.r w * cost w) ≤ C * m := by
    unfold joint jointRef at hcost
    rw [public_kl, public_kl] at hcost
    simpa only [cost, mul_add, sum_add_distrib] using hcost
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨w,_,hk,he,ht⟩ := choose_public a.r cost loss dist (C*m) ε η
    (mul_pos hc hm') hε hη (fun w => (a.hr w).le) a.hr1
    (fun w => add_nonneg (hkl w false) (hkl w true))
    (fun w => add_nonneg (a.error_nn hm w false) (a.error_nn hm w true))
    (fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    hprice hf.error hf.distance
  refine ⟨V,A,L,inferInstance,inferInstance,inferInstance,a.b w,a.p w,fun s => a.q s w,a.d w,
    a.hp w,a.hp1 w,fun s => a.hq s w,fun s => a.hq1 s w,fun s => a.conditional_dom hd s w,
    hk.trans_eq (mul_assoc 4 C (m : ℝ)).symm,ht,hf.privacy w,?_⟩
  rintro (_|_)
  · exact (le_add_of_nonneg_right (a.error_nn hm w true)).trans he
  · exact (le_add_of_nonneg_left (a.error_nn hm w false)).trans he

end UniversalClique.PublicTable
