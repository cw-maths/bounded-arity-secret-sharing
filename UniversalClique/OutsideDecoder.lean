module

public import UniversalClique.OutsideBridge
public import UniversalClique.StableSplit

/-!
# The physical reference observations have the restricted split law

All site histories and pair answers are read on the same target data
as in the actual repair. The retained native panel uses no zero copies
outside the sampled ordinary roles. Its positive probes are unrestricted.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset Grid Replica TargetBits FiniteScore FiniteSetup RelativeEntropy
open scoped Classical

variable {n m d s k R D t : ℕ} {P E X Y : Type}
  (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
  (a : Fin m ↪ Role n d) (B : Finset (Role n d))
  (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
  (test : PhysicalTests k X)
  (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "T" => univ.map a
local notation "ch" => embedChannel e b (ordinaryOrder t)
local notation "L" => embedTarget f e b (nativeRows t)

variable (he : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
    (univ.map a).map (restrictSample e q) = selected f q)
  (hb : ∀ q : Selection P E k R, B.map (restrictSample e q) = outsiders hs f l q)

include he in
theorem channel_target_agrees {Z : Type} {r : ℕ} (F : MixSpace n d k (t+1) X → Z)
    (hF : VisibleInput ((univ.map a).map b) r F) (y : Experiment k t R X P E × X) :
    F (ch y) = F (L (targetData f y)) := by
  refine visible_of_agree hF _ _ rfl (fun i hi => ?_) (fun _ _ => rfl)
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  have h : align b (restrictSample e q) i ∈ selected f q := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [align_apply,← (he q).2]
    exact mem_map.mpr ⟨j,hj,rfl⟩
  rw [embedTarget_zero f e b _ _ _ h]
  rfl

def retainedBase (g r : ℕ) (z : MixSpace n d k (t+1) X) :=
  (TargetBits.publicBits A dec g z,Replica.block (Replica.read (fun _ => mark)) ((univ.map a ∪ B).map b) r z)

def splitObservations (u g r : ℕ) (z : MixSpace n d k (t+1) X) :=
  (((fun i : Pairs m => pair A dec i.val.1 i.val.2 z),
    (fun i => TargetBits.site A dec u i z)),retainedBase a B b test mark g r z)

def channelObservations (u g r : ℕ) (y : Experiment k t R X P E × X) :=
  (((fun i : Pairs m => targetPairBit f test i.val (targetData f y)),
    (fun i => twoWay f a e b test u i (targetData f y))),
    retainedBase a B b test mark g r (ch y))

private theorem target_mem (i : Fin m) : A i ∈ (univ.map a).map b := by
  rw [map_map]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

private theorem pair_visible (i : Pairs m) (u : ℕ) :
    VisibleInput ((univ.map a).map b) u (pair (D := t+1) A dec i.val.1 i.val.2) := by
  have hs : (endpoints i).map A ⊆ (univ.map a).map b := by
    rw [map_map]
    exact map_subset_map.mpr (subset_univ _)
  intro x y h
  exact TargetBits.pair_reads A dec (fun _ _ => ()) (endpoints i) _ _ (by simp [endpoints])
    (by simp [endpoints]) i.property.ne u x y (see_block _ hs le_rfl x y h)

include he in
theorem channel_observations_eq (u g r : ℕ) (y : Experiment k t R X P E × X) :
    channelObservations f a B e b test mark u g r y =
      splitObservations a B b test mark u g r (ch y) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext i
    exact (embed_pair f a e b test he i (targetData f y)).symm.trans
      (channel_target_agrees f a e b he _ (pair_visible a b test i u) y).symm
  funext i
  exact (channel_target_agrees f a e b he _
    (see_site A dec i (target_mem a b i) (le_refl u)) y).symm

theorem split_observations_visible {u g r : ℕ} (hu : u ≤ g) (hg : g ≤ r) :
    VisibleInput ((univ.map a ∪ B).map b) r (splitObservations (t := t) a B b test mark u g r) := by
  intro x y h
  have hsub : (univ.map a).map b ⊆ ((univ.map a ∪ B).map b) := map_subset_map.mpr subset_union_left
  have ht := see_block (fun _ w v => (w,v)) hsub (hu.trans hg) x y h
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact funext fun i => pair_visible a b test i u x y ht
  · exact funext fun i => see_site A dec i (target_mem a b i) le_rfl x y ht
  · exact public_visible A dec _ g x y (block_refines _ _ hg x y h)
  exact see_block _ (Subset.refl _) le_rfl x y h

variable [Fintype X] [Fintype P] [Fintype E] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hf : Placed s f)

private theorem marginal_eq_of_tests {Ω Ω' Z : Type} [Fintype Ω] [Fintype Ω']
    {p : Ω → ℝ} {q : Ω' → ℝ} {x : Ω → Z} {y : Ω' → Z}
    (h : ∀ F : Z → ℝ, (∑ z, p z * F (x z)) = ∑ z, q z * F (y z)) :
    marginal p x = marginal q y := by
  funext w
  simpa only [marginal,mul_ite,mul_one,mul_zero] using h (fun v => if v = w then 1 else 0)

include he hb in
theorem channel_ref_decoder {u g r : ℕ} (hu : u ≤ g) (hg : g ≤ r) :
    marginal ((channel v p t hp hP hk hs f hf l).refLaw v)
      (channelObservations f a B e b test mark u g r) =
    marginal (v.mixSplit p b T B (t+1)) (splitObservations a B b test mark u g r) := by
  apply marginal_eq_of_tests
  intro F
  simp_rw [channel_observations_eq f a B e b test mark he]
  exact channel_ref_mixed hs f l e b (ordinaryOrder t) T B (fun q => (he q).2) hb
    v p hp hP hk hf (r := r) (fun z => F (splitObservations a B b test mark u g r z))
    (fun z y hzy => congrArg F (split_observations_visible a B b test mark hu hg z y hzy))

end UniversalClique.Native
