module

public import UniversalClique.NativeDecoderProbesTarget
public import UniversalClique.NativeStableDecoding
public import UniversalClique.SelectiveDecoder
public import UniversalClique.SplitPhysicalTests
public import UniversalClique.TargetProductBridge

/-!
# The physical predictors on the experiment for the drift bounds

Read the ordered prefix of the two-directional site history. The fine
conditioning input stays unchanged, including the longer histories in
the pair input. No outside zero copy is used by either local predictor.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteSetup Replica Replica.TargetBits FiniteScore RelativeEntropy
open scoped Classical

variable {n m d k R D t u g l c : ℕ} {P E X Y : Type}
  (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d) (e : Layout n d R P E)
  (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)

def prefixSite (h : c ≤ u) (i : Fin m) (x : Site (Fin m) u) : SiteBits m c :=
  fun j r => readSite i x j (Fin.castLE h r)

def nativeRows (t : ℕ) (q : Selection P E k R) : RowOrder k t :=
  fun i => (ordinaryOrder t q i).symm

variable (he : ∀ j : Selection P E k R, a.trans (restrictSample e j) = keyTargets j.1 f j.2 ∧
  (univ.map a).map (restrictSample e j) = selected f j)

local notation "L" => embedTarget f e b (nativeRows t)
local notation "A" => a.trans b
local notation "dec" => assignedTest test a

include he in
private theorem align_target (q : Selection P E k R) (i : Fin m) :
    align b (restrictSample e q) (A i) = (selectedKey f q i).val := by
  rw [Function.Embedding.trans_apply,align_apply]
  exact congrArg (fun z : Fin m ↪ Fin k => z i) (he q).1

include he in
private theorem zero_target (z : TargetData f k t X P E) (i : Fin m) :
    (L z).2 (A i) none = z.2.1 (selectedKey f z.1 i) := by
  have hi := align_target f a e b he z.1 i
  rw [embedTarget_zero _ _ _ _ _ _ (hi.symm ▸ (selectedKey f z.1 i).property)]
  exact congrArg z.2.1 (Subtype.ext hi)

include he in
private theorem positive_target (z : TargetData f k t X P E) (i : Fin m) (hu : u ≤ t)
    (r : Fin u) :
    (L z).2 (A i) (some (Fin.castLE (hu.trans t.le_succ) r)) =
      z.2.2.2.2 (Fin.castLE hu r).succ (selectedKey f z.1 i).val := by
  simp only [embedTarget,align_target f a e b he,nativeRows]
  have ho := ordinaryOrder_succ t z.1 (z.1.2 (target f i)) (Fin.castLE hu r)
  exact congrArg (fun w => z.2.2.2.2 w (selectedKey f z.1 i).val)
    ((ordinaryOrder t z.1 (selectedKey f z.1 i).val).symm_apply_eq.mpr ho.symm)

include he in
private theorem test_target (z : TargetData f k t X P E) (i j : Fin m) (x y : X) :
    dec i j (L z).1 x y = selectDecoder f test i j z.1 (z.2.2.2.1,z.2.2.1,x,y) := by
  have h (r : Fin m) : restrictSample e z.1 (a r) = (selectedKey f z.1 r).val :=
    congrArg (fun w : Fin m ↪ Fin k => w r) (he z.1).1
  simp only [assignedTest,embedTarget,(he z.1).2,h,selectDecoder]

include he in
theorem embed_pair (j : Pairs m) (z : TargetData f k t X P E) :
    pair A dec j.val.1 j.val.2 (L z) = targetPairBit f test j.val z := by
  rw [pair,zero_target f a e b he,zero_target f a e b he,test_target f a e b test he,
    targetPairBit,ite_eq_left j.property]

include he in
theorem embed_site (hc : c ≤ u) (hu : u ≤ t) (i : Fin m) (z : TargetData f k t X P E) :
    prefixSite hc i (TargetBits.site A dec u i (L z)) = targetSiteBits f test c i z := by
  funext j r
  simp only [prefixSite,readSite,TargetBits.site,dite_eq_left (hu.trans t.le_succ),
    targetSiteBits,dite_eq_left (hc.trans hu),mixedPair]
  rcases lt_trichotomy i j with h|h|h
  · simp only [ite_eq_right h.ne,ite_eq_left h,Option.getD_some,zero_target f a e b he,
      positive_target f a e b he _ _ hu,test_target f a e b test he]
    rfl
  · simp [h]
  simp only [ite_eq_right h.ne',ite_eq_right h.not_gt,ite_eq_left h,Option.getD_some,
    zero_target f a e b he,positive_target f a e b he _ _ hu,test_target f a e b test he]
  rfl

include he in
/-- The public decoder list may be shortened independently of the
native panel and of the site histories. -/
theorem embed_public (hc : c ≤ g) (hg : g ≤ t) (y : Experiment k t R X P E × X) :
    (fun i j r s => readPublic (TargetBits.publicBits A dec g (L (targetData f y)))
      i j (Fin.castLE hc r) (Fin.castLE hc s)) =
      Native.publicBits f (selectDecoder f test) (Fin.castLE (hc.trans hg)) y := by
  funext i j r s
  by_cases hij : i < j
  · simp only [readPublic,TargetBits.publicBits,dite_eq_left (hg.trans t.le_succ),
      ite_eq_right hij.ne,ite_eq_left hij,Option.getD_some,Native.publicBits,positivePair,
      positive_target f a e b he _ _ hg,test_target f a e b test he]
    rfl
  simp only [readPublic,Native.publicBits,positivePair,ite_eq_right hij]

section Visibility

variable {I W V : Type} [Fintype I] (a' : V ↪ I) (dec' : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

theorem see_block (m : Bool → W → (I → Option X) → Y)
    {S T : Finset I} (h : S ⊆ T) (hd : u ≤ g) :
    VisibleInput T g (Replica.block (read (D := D) m) S u) := by
  intro x y he
  refine (display_eq _).mpr fun b r hr => ?_
  exact congrArg (fun z => m b z.1 z.2)
    ((display_eq _).mp he b r ⟨old_mono hd hr.1,hr.2.trans h⟩)

theorem see_site {T : Finset I} (i : V) (hi : a' i ∈ T) (hu : u ≤ g) :
    VisibleInput T g (TargetBits.site (D := D) a' dec' u i) := by
  intro x y he
  exact TargetBits.site_reads a' dec' (fun _ _ => ()) u i x y
    (see_block _ (singleton_subset_iff.mpr hi) hu x y he)

def fineBase (g l : ℕ) (z : Space I W X D) :=
  (TargetBits.publicBits a' dec' g z,Replica.block (read (fun _ => native)) univ l z)

theorem localSite_visible (i : V) (hg : g ≤ l) :
    VisibleInput {a' i} g (fun z : Space I W X D =>
      localSite a' g i (fineBase a' dec' native g l z)) := by
  intro x y he
  simp only [localSite,fineBase,restrict_native_eq native hg]
  exact Prod.ext (public_visible a' dec' _ _ x y he)
    (see_block _ (Subset.refl _) le_rfl x y he)

theorem localPair_visible (S : Finset V) (hu : u ≤ g) (hg : g ≤ l) :
    VisibleInput (S.map a') g (fun z : Space I W X D =>
      localPair a' u g S ((fun i => TargetBits.site a' dec' u i z),fineBase a' dec' native g l z)) := by
  intro x y he
  simp only [localPair,fineBase,restrict_native_eq native (hu.trans hg)]
  refine Prod.ext (congrArg (restrictPublic u) (public_visible a' dec' _ _ x y he))
    (Prod.ext (see_block _ (Subset.refl _) hu x y he) ?_)
  funext i
  dsimp only
  split
  next hi => exact congrArg some (see_site a' dec' i (mem_map.mpr ⟨i,hi,rfl⟩) hu x y he)
  rfl

private theorem see_more {Out : Type} {S T : Finset I} {x : Space I W X D → Out}
    (h : S ⊆ T) (hx : VisibleInput S g x) : VisibleInput T g x :=
  fun z w he => hx z w (see_block _ h le_rfl z w he)

end Visibility

variable [Fintype X] [Fintype P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hp : v.Marginals p)
  (native : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)

local notation "baseObs" => fineBase (D := t+1) A dec native g l
local notation "ρ" => v.mixProduct p b (univ.map a) (t+1)

def prefixBoth {V : Type} (hc : c ≤ u) (x : Site V u) : Site V c :=
  fun i r => x i (Fin.castLE hc r)

omit [Fintype X] in
theorem prefixBoth_eq {V I W : Type} (a' : V ↪ I) (dec' : V → V → W → X → X → Bool)
    (hc : c ≤ u) (hu : u ≤ D) (i : V) (z : Space I W X D) :
    prefixBoth hc (TargetBits.site a' dec' u i z) = TargetBits.site a' dec' c i z := by
  funext j r
  simp only [prefixBoth,TargetBits.site,dite_eq_left hu,dite_eq_left (hc.trans hu)]
  rfl

include he hP hk hp in
theorem two_way_version (i : Fin m) (hc : c ≤ u) (hu : u ≤ t+1) (hug : u ≤ g) (hg : g ≤ l)
    {F : TargetBits.Public (Fin m) g × Replica.Display (Fin k) Y (t+1) →
      Site (Fin m) u → ℝ}
    (hF : Version ρ (TargetBits.site A dec u i) (fun z => localSite A g i (baseObs z)) F) :
    Version (targetProduct f v p t P E) (TargetBits.site A dec c i ∘ L)
      (fun z => localSite A g i (baseObs (L z))) (fun w => marginal (F w) (prefixBoth hc)) := by
  have hi : A i ∈ (univ.map a).map b := by rw [map_map]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hv := (targetProduct_mixed_version f e b (nativeRows t) (univ.map a)
    (fun q => (he q).2) v p hP hk hp (see_site A dec i hi hug)
    (see_more (singleton_subset_iff.mpr hi) (localSite_visible A dec native i hg)) hF).map
      (prefixBoth hc)
  rw [show prefixBoth hc ∘ TargetBits.site A dec u i ∘ L =
    TargetBits.site A dec c i ∘ L from funext fun z => prefixBoth_eq A dec hc hu i (L z)] at hv
  exact hv

include he hP hk hp in
theorem physical_site_version (i : Fin m) (hc : c ≤ u) (hu : u ≤ t) (hug : u ≤ g) (hg : g ≤ l)
    {F : TargetBits.Public (Fin m) g × Replica.Display (Fin k) Y (t+1) →
      Site (Fin m) u → ℝ}
    (hF : Version ρ (TargetBits.site A dec u i) (fun z => localSite A g i (baseObs z)) F) :
    Version (targetProduct f v p t P E) (targetSiteBits f test c i)
      (fun z => localSite A g i (baseObs (L z))) (fun w => marginal (F w) (prefixSite hc i)) := by
  have hi : A i ∈ (univ.map a).map b := by rw [map_map]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hv := (targetProduct_mixed_version f e b (nativeRows t) (univ.map a)
    (fun q => (he q).2) v p hP hk hp (see_site A dec i hi hug)
    (see_more (singleton_subset_iff.mpr hi) (localSite_visible A dec native i hg)) hF).map
      (prefixSite hc i)
  rw [show prefixSite hc i ∘ TargetBits.site A dec u i ∘ L =
    targetSiteBits f test c i from funext (embed_site f a e b test he hc hu i)] at hv
  exact hv

include he hP hk hp in
theorem physical_pair_version (j : Pairs m) (hu : u ≤ g) (hg : g ≤ l)
    {G : TargetBits.Public (Fin m) u × Replica.Display (Fin k) Y (t+1) ×
      (Fin m → Option (Site (Fin m) u)) → Bool → ℝ}
    (hG : Version ρ (pair A dec j.val.1 j.val.2)
      (fun z => localPair A u g (endpoints j)
        ((fun i => TargetBits.site A dec u i z),baseObs z)) G) :
    Version (targetProduct f v p t P E) (targetPairBit f test j.val)
      (fun z => localPair A u g (endpoints j)
        ((fun i => TargetBits.site A dec u i (L z)),baseObs (L z))) G := by
  have hs : (endpoints j).map A ⊆ (univ.map a).map b := by
    rw [map_map]
    exact map_subset_map.mpr (subset_univ _)
  have hx : VisibleInput ((univ.map a).map b) g
      (pair (D := t+1) A dec j.val.1 j.val.2) := by
    intro x y h
    exact TargetBits.pair_reads A dec (fun _ _ => ()) (endpoints j) _ _ (by simp [endpoints])
      (by simp [endpoints]) j.property.ne g x y (see_block _ hs le_rfl x y h)
  have hv := targetProduct_mixed_version f e b (nativeRows t) (univ.map a)
    (fun q => (he q).2) v p hP hk hp hx
    (see_more hs (localPair_visible A dec native (endpoints j) hu hg)) hG
  rw [show pair A dec j.val.1 j.val.2 ∘ L = targetPairBit f test j.val from
    funext (embed_pair f a e b test he j)] at hv
  exact hv

end UniversalClique.Native
