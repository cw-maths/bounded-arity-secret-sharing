module

public import UniversalClique.NativeKeyTable
public import UniversalClique.OutsideComparison
public import UniversalClique.RevealMark
public import UniversalClique.FiniteChannel

/-!
# One native extension of both branches and their split reference

A triple records the actual target keys, the message and the outside
context. Draw all missing native keys and all probes conditional on the
native part of the triple, preserving its message. All three resulting
laws have the same marginal on the entire array of native keys and probes.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open RelativeEntropy FiniteScore Native Finset
open scoped Classical

variable {k : ℕ} {X : Type} [Fintype X] {δ : ℝ}

def portion {t : ℕ} (T B : Finset (Fin k)) (w : KeyDraw k t X) :=
  ((fun i : T => w.1.2 i.val),w.1.1,(fun i : B => w.1.2 i.val))

variable (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (T B : Finset (Fin k))

def extend (a : Triple T B X) (y : KeyDraw k t X × X) : ℝ :=
  if y.2 = a.2.1 then ArmRepair.update (v.probed p t) (portion T B) (a.1,a.2.2) y.1 else 0

theorem extend_nn (hp : v.Marginals p) : ∀ a y, 0 ≤ v.extend p t T B a y := by
  intro a y
  unfold extend
  split
  · exact ArmRepair.update_nn _ _ (v.probed_nn p t hp) _ _
  exact le_rfl

theorem extend_sum (hp : v.Marginals p) : ∀ a, ∑ y, v.extend p t T B a y = 1 := by
  intro a
  rw [Fintype.sum_prod_type]
  simpa only [extend,sum_ite_eq',mem_univ,ite_true] using
    ArmRepair.update_sum _ (portion T B) (v.probed_sum p t hp) (a.1,a.2.2)

theorem probed_portion (hp : v.Marginals p) :
    marginal (v.probed p t) (portion T B) = marginal (v.original T B) (fun a => (a.1,a.2.2)) := by
  let f := fun w : X × (Fin k → X) =>
    ((fun i : T => w.2 i.val),w.1,(fun i : B => w.2 i.val))
  have hf : marginal (v.probed p t) (portion T B) =
      marginal (marginal (v.probed p t) Prod.fst) f :=
    (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) (v.probed p t) Prod.fst f)).symm
  rw [hf,v.probed_keys p t hp,weights_map,keyLaw,PMF.map_comp]
  unfold original withBit
  rw [weights_map,weights_map,PMF.map_comp,PMF.map_comp]
  rfl

theorem extend_native (hp : v.Marginals p) (q : Triple T B X → ℝ)
    (hq : marginal q (fun a => (a.1,a.2.2)) =
      marginal (v.original T B) (fun a => (a.1,a.2.2))) :
    marginal (push (v.extend p t T B) q) Prod.fst = v.probed p t := by
  rw [← v.probed_portion p t T B hp] at hq
  funext w
  let f := fun a : Triple T B X => (a.1,a.2.2)
  let g := fun b => ArmRepair.update (v.probed p t) (portion T B) b w
  have he := marginal_sum q f g
  unfold f at he
  rw [hq] at he
  rw [marginal,Fintype.sum_prod_type,sum_eq_single w]
  · simp only [ite_true,push]
    rw [sum_comm]
    simp only [extend,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    refine he.symm.trans ?_
    simp only [g,ArmRepair.update_mass _ _ (v.probed_nn p t hp)]
    rw [sum_eq_single (portion T B w)]
    · exact ite_eq_left rfl
    · exact fun _ _ h => ite_eq_right (Ne.symm h)
    simp
  · intro z _ hz
    simp [hz]
  simp

theorem extend_ref (hp : v.Marginals p) :
    marginal (push (v.extend p t T B) (v.comparison T B)) Prod.fst = v.probed p t :=
  v.extend_native p t T B hp _ (split_first _ (v.original_nn T B))

theorem extend_actual (hp : v.Marginals p) (ha : v.Accurate δ) (s : Bool) :
    marginal (push (v.extend p t T B) (v.actual T B s)) Prod.fst = v.probed p t := by
  have he := branch_private v.law (targets T) Prod.fst (message T) (outside B)
    (fun z => (z.1,z.2.2)) (v.native_private ha T B)
  exact v.extend_native p t T B hp _ (common_projection _ _ he s)

theorem ref_portion (hp : v.Marginals p) :
    marginal (v.comparison T B) (fun a => (a.1,a.2.2)) = marginal (v.probed p t) (portion T B) :=
  (split_first _ (v.original_nn T B)).trans (v.probed_portion p t T B hp).symm

theorem actual_portion (hp : v.Marginals p) (ha : v.Accurate δ) (s : Bool) :
    marginal (v.actual T B s) (fun a => (a.1,a.2.2)) = marginal (v.probed p t) (portion T B) := by
  have he := branch_private v.law (targets T) Prod.fst (message T) (outside B)
    (fun z => (z.1,z.2.2)) (v.native_private ha T B)
  exact (common_projection _ _ he s).trans (v.probed_portion p t T B hp).symm

theorem extend_support (a : Triple T B X) (y : KeyDraw k t X × X)
    (hx : 0 < marginal (v.probed p t) (portion T B) (a.1,a.2.2))
    (hy : 0 < v.extend p t T B a y) :
    portion T B y.1 = (a.1,a.2.2) ∧ y.2 = a.2.1 := by
  by_cases hm : y.2 = a.2.1
  · refine ⟨?_,hm⟩
    by_contra hn
    simp [extend,hm,ArmRepair.update,hx.ne',hn] at hy
  simp [extend,hm] at hy

end UniversalClique.FiniteSetup
