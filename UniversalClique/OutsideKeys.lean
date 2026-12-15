module

public import UniversalClique.MessagePairCost
public import UniversalClique.BranchError
public import UniversalClique.SplitBranches
public import UniversalClique.ConditionalProduct
public import UniversalClique.SplitMarginals

/-!
# Comparison at any fixed set of outside keys

Record the target keys, the single requested message, and the public
information together with the chosen outside keys. The comparison law
uses the native target and message marginals given that outside context.
The same law is used in both secret branches.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy

variable {k : ℕ} {X : Type} [Fintype X]

abbrev Triple (T B : Finset (Fin k)) (X : Type) :=
  (T → X) × X × (X × (B → X))

def targets (T : Finset (Fin k)) (w : RecordSpace k X) : T → X := fun i => w.2.2.1 i.val

def message (T : Finset (Fin k)) (w : RecordSpace k X) := w.2.2.2 T

def outside (B : Finset (Fin k)) (w : RecordSpace k X) : X × (B → X) :=
  (w.2.1,fun i => w.2.2.1 i.val)

variable (v : FiniteSetup k X) (T B : Finset (Fin k))

def withBit := weights (v.law.map (full (targets T) Prod.fst (message T) (outside B)))

def actual (s : Bool) : Triple T B X → ℝ := branch (v.withBit T B) s

def original : Triple T B X → ℝ := marginal (v.withBit T B) dropBit

def comparison : Triple T B X → ℝ := splitLaw (v.original T B)

variable {T B} in
def one (i : T) (w : Triple T B X) := (w.1 i,w.2)

variable {T B} in
def pairTest (i j : T) (d : X × X × X × X → Bool) (w : Triple T B X) : Bool :=
  d (w.2.2.1,w.2.1,w.1 i,w.1 j)

theorem original_nn : ∀ z, 0 ≤ v.original T B z :=
  marginal_nonneg (weights_nn _) dropBit

theorem original_sum : ∑ z, v.original T B z = 1 := by
  unfold original withBit
  rw [weights_map, weights_sum]

variable {T B} {δ : ℝ}

theorem singleton_private (ha : v.Accurate δ) (ht : 2 ≤ T.card) (hb : Disjoint T B)
    (i : T) :
    Private v.law Prod.fst (fun w => one i (targets T w,message T w,outside B w)) := by
  obtain ⟨_,_,_,h⟩ := ha
  have hi := (h T ht).2 i.val i.property
  apply hi.of_factors
  intro w w' e
  have he := congrArg Prod.fst e
  have hkey (j) (hj : j ∈ insert i.val Tᶜ) : w.2.2.1 j = w'.2.2.1 j :=
    congrFun (congrArg Prod.snd he) ⟨j,hj⟩
  have hz := congrArg Prod.fst he
  have hm : w.2.2.2 T = w'.2.2.2 T := congrArg Prod.snd e
  refine Prod.ext (hkey _ (mem_insert_self _ _)) (Prod.ext hm (Prod.ext hz ?_))
  funext j
  exact hkey _ (mem_insert_of_mem (mem_compl.mpr
    (fun hmem => disjoint_left.mp hb hmem j.property)))

theorem message_private (ha : v.Accurate δ) (ht : 2 ≤ T.card) (hb : Disjoint T B) :
    Private v.law Prod.fst (fun w => (message T w,outside B w)) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  exact (v.singleton_private ha ht hb ⟨i,hi⟩).postprocess Prod.snd

theorem native_private (ha : v.Accurate δ) (T B : Finset (Fin k)) :
    Private v.law Prod.fst (fun w => (targets T w,outside B w)) := by
  apply ha.1.of_factors
  intro w w' h
  have he (i : Fin k) : w.2.2.1 i = w'.2.2.1 i :=
    congrFun (congrArg Prod.snd h) ⟨i,mem_univ _⟩
  have hz := congrArg Prod.fst h
  exact Prod.ext (funext fun i => he i.val) (Prod.ext hz (funext fun i => he i.val))

theorem outside_cost (ha : v.Accurate δ) {C : ℝ} (hw : v.setup.Within C)
    (ht : 2 ≤ T.card) (hb : Disjoint T B) :
    kl (v.actual T B false) (v.comparison T B) + kl (v.actual T B true) (v.comparison T B)
      ≤ 2 * (Real.log 2 * (C * T.card + 1)) := by
  have hp := full_private v.law (targets T) Prod.fst (message T) (outside B)
    (v.message_private ha ht hb)
  refine (split_branch_cost _ hp).trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (split_cost v.law (targets T) (fun w => (w.1,message T w)) (outside B)).trans_le ?_
  exact mul_le_mul_of_nonneg_left (v.joint_bit_bound hw ht B hb) BoundedArity.log_two_pos.le

/-- A single decoder on the public observation, message and two selected
keys works in both branches. It has no access to the outside keys. -/
theorem outside_decoding (ha : v.Accurate δ) (ht : 2 ≤ T.card) (B : Finset (Fin k))
    (i j : T) (hne : i ≠ j) :
    ∃ d : X × X × X × X → Bool, ∀ s,
      marginal (v.actual T B s) (pairTest i j d) (!s) ≤ 2*δ := by
  obtain ⟨_,good,hgood,h⟩ := ha
  obtain ⟨d,hd⟩ := (h T ht).1 i i.property j j.property (fun e => hne (Subtype.ext e))
  exact ⟨d,branch_error v.law (targets T) Prod.fst (message T) (outside B)
    good δ hgood (pairTest i j d) hd⟩

end UniversalClique.FiniteSetup
