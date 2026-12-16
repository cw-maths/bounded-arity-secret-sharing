module

public import UniversalClique.SplitPredictor
public import UniversalClique.SplitMixtureCost

/-!
# Likelihood readout with one predictor across random assignments

Use the alignment to give a fixed address to each support of roles.
The assignment need not be part of the visible display. Evaluating the
predictor with one positive row for synthetic keys recovers its original
mean error under the tagged product experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset RelativeEntropy FiniteScore
open scoped Classical

variable {n d k D : ℕ} {X Z : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (b : Sample n d k) (U : Finset (Fin n)) (r : ℝ → Z)
  (c : Z → ℝ) (f : Sample n d k × (X × (Fin k → X)) → ℝ)
  (hf : Reads (view (rounded (c ∘ r) (v.likelihood n d p)) U d) f) (j : Fin D)

def mixMark (w : Sample n d k × X × X) (a : Fin k → Option X) :=
  v.splitMark p w.1 U r w.2 (fun i => a ((align b w.1).symm i))

def mixPredict (y : MixSpace n d k D X) :=
  f (y.1.1,repChosen ((native d U).map y.1.1) j (toPhysical b y))

def mixAddr (A : Finset (Role n d)) : Replica.Address (Fin k) D :=
  fun i => if i ∈ A.map b then some (if i ∈ (native d U).map b then none else some j)
    else none

private theorem mixAddr_old (A : Finset (Role n d)) :
    Replica.Old (j.val+1) (mixAddr b U j A) := by
  intro i t ht
  unfold mixAddr at ht
  split at ht
  · split at ht
    · cases ht
    have he := Option.some.inj (Option.some.inj ht)
    rw [← he]
    exact Nat.lt_succ_self _
  cases ht

private theorem aligned_mem (s : Sample n d k) (A : Finset (Role n d)) (i : Fin k) :
    (align b s).symm i ∈ A.map b ↔ i ∈ A.map s := by
  rw [mem_map,mem_map]
  exact exists_congr fun a => and_congr_right fun _ => by rw [Equiv.eq_symm_apply,align_apply]

theorem mixMark_read (A : Finset (Role n d)) (hv : Visible U d A) (y : MixSpace n d k D X) :
    Replica.read (fun _ => v.mixMark p b U r) false (mixAddr b U j A) y =
      some (r (v.likelihood n d p A
        (y.1.1,repChosen ((native d U).map y.1.1) j (toPhysical b y)))) := by
  let z := repChosen ((native d U).map y.1.1) j (toPhysical b y)
  have he : (fun i => (mixAddr b U j A ((align b y.1.1).symm i)).map
      (y.2 ((align b y.1.1).symm i))) = (observe (A.map y.1.1) z).2 := by
    funext i
    simp only [mixAddr,aligned_mem,observe,z,repChosen,toPhysical]
    split <;> rfl
  simp only [Replica.read,mixMark]
  rw [he]
  exact v.splitMark_observe p y.1.1 U r A hv z y.1.2.2

include hf in
theorem mixPredictor_block :
    Reads (Replica.block (Replica.read (fun _ => v.mixMark p b U r)) univ (j.val+1))
      (mixPredict b U f j) := by
  intro y y' hy
  apply hf
  funext A
  by_cases hv : Visible U d A
  · have he := (Replica.display_eq _).mp hy false (mixAddr b U j A)
      ⟨mixAddr_old _ _ _ _,subset_univ _⟩
    rw [v.mixMark_read p b U r j A hv,v.mixMark_read p b U r j A hv] at he
    simp only [view,ite_eq_left hv,rounded,Function.comp_apply]
    exact congrArg c (Option.some.inj he)
  simp only [view,ite_eq_right hv]

variable (T B : Finset (Role n d)) (hp : v.Marginals p) (hTB : T ∪ B = native d U)

include hp in
theorem mixChosen_test :
    (∑ y, v.mixProduct p b T D y * mixPredict b U f j y) =
      ∑ z, tagged (v.reference p) z * f z := by
  refine (v.mixProduct_test p b T D (fun s z =>
    f (s,repChosen ((native d U).map s) j z))).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [← marginal_sum (v.repProduct p (T.map s) D) (repChosen ((native d U).map s) j)
    (fun z => f (s,z)),v.repProduct_chosen p (T.map s) _ _ hp]
  simp only [tagged,mul_sum,mul_assoc]

include hTB in
theorem mixLikelihood_chosen (y : MixSpace n d k D X) :
    v.mixLikelihood p b T B D y =
      v.likelihood n d p (native d U)
        (y.1.1,repChosen ((native d U).map y.1.1) j (toPhysical b y)) := by
  let s := y.1.1
  have ht : (native d U).map s = T.map s ∪ B.map s := by rw [← hTB,map_union]
  rw [← v.splitLikelihood_sample p (T.map s) (B.map s) s _ ht]
  let z := toPhysical b y
  change v.splitLikelihood p (T.map s) (B.map s) (splitKeys _ _ (repZero z)) = _
  apply congrArg (v.splitLikelihood p (T.map s) (B.map s))
  apply (splitKeys_eq _ _ _ _).mpr
  apply (observe_eq _ _ _).mpr
  refine ⟨rfl,fun i hi => ?_⟩
  exact (congrArg (z.2 i) (ite_eq_left (ht.symm ▸ hi))).symm

include hp hTB in
theorem mixPredictor_error :
    (∑ y, v.mixProduct p b T D y * |v.mixLikelihood p b T B D y - mixPredict b U f j y|) =
      ∑ z, tagged (v.reference p) z * |v.likelihood n d p (native d U) z - f z| := by
  simp only [v.mixLikelihood_chosen p b U j T B hTB]
  exact v.mixChosen_test p b U (fun z => |v.likelihood n d p (native d U) z - f z|) j T hp

end UniversalClique.FiniteSetup
