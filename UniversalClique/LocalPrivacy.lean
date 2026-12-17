module

public import UniversalClique.LocalDraw

/-!
# The lifted laws in the two actual branches

A vertex table is sampled using only its local record and its repaired
history. The other tables integrate out. Exact equality of the two
singleton laws therefore survives the augmentation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.LocalDraw

open Finset hiding attach
open ArrayModel RelativeEntropy Selective PrivateTable FiniteScore ArmRepair MergeUpper
open HistoryChain.Records
open scoped Classical

theorem coordinate {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (p : I → T → ℝ) (hp : ∀ i, Law (p i)) (i : I) (g : T → ℝ) :
    (∑ t, independent p t * g (t i)) = ∑ y, p i y * g y := by
  unfold independent
  rw [resample p (fun j => (hp j).norm) i (fun t => g (t i))]
  simp only [Function.update_self,← sum_mul,
    ← Fintype.prod_sum (κ := fun _ : I => T) p,(hp _).norm,prod_const_one,one_mul]

variable {m : ℕ} {V A L X H Y : Type} [Fintype Y] [Fintype X] [Fintype H]
    [Fintype V] [Fintype A] [Fintype L] (d : LocalDraw m V A L X H Y)

local notation "Raw" => Outcome m V A L
local notation "Input" => Answers m Y × Raw
local notation "Rec" => Site m (V × (X → Y)) A

def view (i : Fin m) (u : Input) := (u.1.2 i,u.2.1 i)

def localMean (i : Fin m) (g : Rec → ℝ) (w : Y × Site m V A) :=
  ∑ t, write (d.p i) (d.site i w.2) w.1 t * g ((w.2.1,t),w.2.2)

theorem site_test (i : Fin m) (g : Rec → ℝ) (u : Input) :
    (∑ z, d.emit u z * g ((tests d.decoder).view i z)) =
      d.localMean i g (view i u) := by
  unfold emit
  rw [marginal_sum,Fintype.sum_prod_type,sum_comm]
  let p := fun j => write (d.p j) (d.addr u.2 j) (u.1.2 j)
  have hp : ∀ j, Law (p j) := fun j => write_law _ (d.hp j) _ _
  have h := fillSome_law (fun e : Fin m × Fin m => e.1 < e.2)
    d.q d.hq (d.pairAddr u.2 u.1.2) u.1.1
  rw [show (fun a b : Fin m × Fin m => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin m × Fin m)) from Subsingleton.elim _ _] at h
  simp only [tables,encode,tests,withSeeds,← sum_mul,← mul_sum,h.norm,mul_one]
  exact coordinate p hp i (fun t => g (((u.2.1 i).1,t),(u.2.1 i).2))

theorem singleton (μ : Input → ℝ) (i : Fin m) (g : Rec → ℝ) :
    (∑ z, marginal (push d.emit μ) ((tests d.decoder).view i) z * g z) =
      ∑ w, marginal μ (view i) w * d.localMean i g w := by
  rw [marginal_sum,push_test,marginal_sum]
  exact sum_congr rfl fun u _ => congrArg (μ u * ·) (d.site_test i g u)

theorem privacy (μ : Bool → Input → ℝ)
    (h : ∀ i, marginal (μ false) (view i) = marginal (μ true) (view i)) :
    (tests d.decoder).privacy (fun s => push d.emit (μ s)) = 0 := by
  have e (i : Fin m) : marginal (push d.emit (μ false)) ((tests d.decoder).view i) =
      marginal (push d.emit (μ true)) ((tests d.decoder).view i) := by
    funext r
    let g : Rec → ℝ := fun t => if t = r then 1 else 0
    have he := d.singleton (μ false) i g
    rw [h i,← d.singleton (μ true)] at he
    simpa [g] using he
  simp [Tests.privacy,e,tv]

def failure (s : Bool) (u : Input) : ℝ := if u.1.1 = fun _ => s then 0 else 1

theorem loss (μ : Input → ℝ) (hμ : ∀ u, 0 ≤ μ u) (s : Bool) (i k : Fin m) (hne : i ≠ k) :
    (tests d.decoder).loss (push d.emit μ) s i k ≤ ∑ u, μ u * failure s u := by
  rw [Tests.loss,push_test]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hμ u)
  unfold emit
  rw [marginal_sum]
  have h := d.tables_law u.2 u.1
  refine le_trans ?_ (show (∑ t, d.tables u.2 u.1 t * failure s u) ≤ failure s u by
    rw [← sum_mul,h.norm,one_mul])
  apply sum_le_sum
  intro t _
  by_cases ht : d.tables u.2 u.1 t = 0
  · simp [ht]
  obtain ⟨j,hj⟩ := d.reads _ _ _ ht i k hne
  apply mul_le_mul_of_nonneg_left _ (h.nn _)
  by_cases hu : u.1.1 = fun _ => s
  · simp [failure,hj,hu]
  simp only [failure,ite_eq_right hu]
  split <;> norm_num

theorem error (hm : 2 ≤ m) (μ : Input → ℝ) (hμ : ∀ u, 0 ≤ μ u) (s : Bool) :
    (tests d.decoder).error (push d.emit μ) s ≤ ∑ u, μ u * failure s u := by
  let E := ∑ u, μ u * failure s u
  have hk (i k : Fin m) :
      (if i = k then 0 else (tests d.decoder).loss (push d.emit μ) s i k) ≤
        E - (if i = k then E else 0) := by
    by_cases he : i = k
    · simp [he]
    simpa only [ite_eq_right he,sub_zero] using d.loss μ hμ s i k he
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => hk i k
  simp only [sum_sub_distrib,sum_const,sum_ite_eq,mem_univ,ite_true,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  rw [Tests.error,div_le_iff₀ (mul_pos (by positivity) (sub_pos.mpr hm'))]
  refine hs.trans_eq ?_
  unfold E
  ring

theorem distance (b : Kernels m V A L) (μ : Input → ℝ) :
    tv (push d.emit μ) (d.model b).law ≤ tv μ (attach b.law d.coarse) := by
  rw [← d.reference]
  have he (v : Input → ℝ) : push d.emit v = marginal (attach v d.emit) Prod.fst := by
    funext z
    rw [marginal,Fintype.sum_prod_type,sum_eq_single z]
    · simp [push,attach]
    · intro w _ hw
      simp [hw]
    simp
  rw [he,he]
  refine (contract _ _ _).trans_eq ?_
  exact attach_change _ _ _ (fun u => (d.emit_law u).nn) (fun u => (d.emit_law u).norm)

end UniversalClique.LocalDraw
