module

public import UniversalClique.OutsideLayout
public import UniversalClique.NativeDecoderProbesTarget
public import UniversalClique.TargetProductBridge

/-!
# Transporting the split law with the outside keys retained

The channel resamples the unused physical keys. These keys need not
have the split replica law, so the equality of tests only allows zero
copies on target and outside roles. All probes and the latent data of
the restricted experiment are allowed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore FiniteSetup Replica
open scoped Classical

variable {n m d s k R D t : ℕ} {P E X : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (π : Selection P E k R → RowOrder k t)

def embedChannel (y : Experiment k t R X P E × X) : MixSpace n d k (t+1) X :=
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  let z := restrictSample e q
  ((z,y.1.1.2.1.1,y.2),fun i =>
    let j := align b z i
    fun c => match c with
      | none => y.1.1.2.1.2 j
      | some r => y.1.1.2.2 ((π q j).symm r) j)

variable (T B : Finset (Role n d))
  (he : ∀ q : Selection P E k R, T.map (restrictSample e q) = selected f q)
  (hb : ∀ q : Selection P E k R, B.map (restrictSample e q) = outsiders hs f l q)

theorem visible_of_agree {r : ℕ} {S : Finset (Fin k)} {W A : Type}
    {F : Space (Fin k) W X (t+1) → A} (hF : VisibleInput S r F)
    (x y : Space (Fin k) W X (t+1)) (hw : x.1 = y.1)
    (hz : ∀ i ∈ S, x.2 i none = y.2 i none)
    (hp : ∀ i j, x.2 i (some j) = y.2 i (some j)) : F x = F y := by
  apply hF
  refine (display_eq _).mpr fun _ a ha => Prod.ext hw ?_
  funext i
  change (a i).map _ = (a i).map _
  cases h : a i with
  | none => rfl
  | some c =>
    cases c with
    | none => exact congrArg some (hz i (ha.2 ((mem_zeros i).mpr h)))
    | some j => exact congrArg some (hp i j)

include he hb in
private theorem aligned_key (q : Selection P E k R) (i : Fin k) (hi : i ∈ (T ∪ B).map b) :
    align b (restrictSample e q) i ∈ selected f q ∪ outsiders hs f l q := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  rw [align_apply,← he q,← hb q,← map_union]
  exact mem_map.mpr ⟨j,hj,rfl⟩

private theorem recovered (q : Selection P E k R) (w : KeyDraw k t X × X)
    (i : Fin k) (hi : i ∈ selected f q ∪ outsiders hs f l q) :
    (fromInputs t hs f l q (recoverTriple (selected f q) (outsiders hs f l q) w)
      w.1.2).1.1.2.1.2 i = w.1.1.2 i := by
  simp only [fromInputs,label,recoverTriple,portion]
  split
  · rfl
  next hn =>
    rw [dite_eq_left ((mem_union.mp hi).resolve_left hn)]

include he hb in
private theorem embed_test {r : ℕ} (F : MixSpace n d k (t+1) X → ℝ)
    (hF : VisibleInput ((T ∪ B).map b) r F) (y : Experiment k t R X P E × X) :
    F (embedChannel e b π y) = testOnInputs hs f l
      (fun q a w => F (embedChannel e b π (fromInputs t hs f l q a w))) y := by
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  refine visible_of_agree hF _ _ rfl (fun i hi => ?_) (fun _ _ => rfl)
  exact (recovered hs f l q (y.1.1.2,y.2) _ (aligned_key hs f l e b T B he hb q i hi)).symm

def liftSplit (z : FiniteScore.Sample n d k) (w : SplitSpace k (t+1) X) :
    MixSpace n d k (t+1) X := ((z,w.1),fun i => w.2 (align b z i))

include he hb in
private theorem replica_agrees {r : ℕ} (F : MixSpace n d k (t+1) X → ℝ)
    (hF : VisibleInput ((T ∪ B).map b) r F) (q : Selection P E k R) (w : SplitSpace k (t+1) X) :
    F (liftSplit b (restrictSample e q) w) =
      F (embedChannel e b π (fromInputs t hs f l q
        (repTriple (selected f q) (outsiders hs f l q) w) (reorder (π q) (repProbes w)))) := by
  refine visible_of_agree hF _ _ rfl (fun i hi => ?_) (fun i j => ?_)
  · exact (recovered hs f l q (((w.1.1,fun j => w.2 j none),reorder (π q) (repProbes w)),w.1.2)
      _ (aligned_key hs f l e b T B he hb q i hi)).symm
  simp only [embedChannel,liftSplit,fromInputs,label,Prod.mk.eta,reorder,repProbes,
    Equiv.coe_fn_mk,Equiv.apply_symm_apply]

variable [Fintype X] [Fintype P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hf : Placed s f)

include he hb in
theorem channel_ref_mixed {r : ℕ} (F : MixSpace n d k (t+1) X → ℝ)
    (hF : VisibleInput ((T ∪ B).map b) r F) :
    (∑ y, (channel v p t hp hP hk hs f hf l).refLaw v y * F (embedChannel e b π y)) =
      ∑ z, v.mixSplit p b T B (t+1) z * F z := by
  let H := fun z (w : SplitSpace k (t+1) X) => F (liftSplit b z w)
  have hm := v.mixSplit_test p b T B (t+1) H
  have hinv (z : MixSpace n d k (t+1) X) : H z.1.1 (toPhysical b z) = F z := by
    simp [H,toPhysical,liftSplit]
  simp_rw [hinv] at hm
  refine Eq.trans (sum_congr rfl fun y _ => congrArg
    ((channel v p t hp hP hk hs f hf l).refLaw v y * ·)
    (embed_test hs f l e b π T B he hb F hF y)) ?_
  rw [channel_ref_test hs f l v p t hp hP hk hf,hm,← selection_restriction e hP hk]
  refine sum_congr rfl fun q _ => congrArg ((Fintype.card (Selection P E k R) : ℝ)⁻¹ * ·) ?_
  rw [he q,hb q]
  refine (repSplit_reordered v p t hp (selected f q) (outsiders hs f l q) (π q)
    (fun a w => F (embedChannel e b π (fromInputs t hs f l q a w)))).symm.trans ?_
  exact sum_congr rfl fun w _ => congrArg (v.repSplit p (selected f q) (outsiders hs f l q) (t+1) w * ·)
    (replica_agrees hs f l e b π T B he hb F hF q w).symm

end UniversalClique.Native
