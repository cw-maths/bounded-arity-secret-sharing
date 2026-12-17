module

public import UniversalClique.ChannelRepair
public import UniversalClique.LocalExtract
public import UniversalClique.TableActual
public import UniversalClique.TableSitePrivacy

/-!
# Applying the same repair to the retained and physical observations
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Replica TargetBits FiniteScore FiniteSetup Selective RelativeEntropy
open Finset hiding attach
open ArmRepair
open scoped Classical

variable {m n h s D c j g L : ℕ} {r : Reservoir} {Y : Type} [Fintype Y]
    (test : PhysicalTests r.k r.X) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (hf : Placed s f) (l : ℕ) (a : Fin m ↪ Role n h) (O : Finset (Role n h))
    (e : Layout n h r.R r.P r.E) (b : FiniteScore.Sample n h r.k)
    (mark : FiniteScore.Sample n h r.k × r.X × r.X → (Fin r.k → Option r.X) → Y)
    (ha : ∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (ho : ∀ q : Selection r.P r.E r.k r.R, O.map (restrictSample e q) = outsiders hs f l q)
    (hc : c ≤ j) (hj : j ≤ g) (hg : g ≤ L) (hL : L ≤ r.t)

local notation "ch" => channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
local notation "A'" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget (X := r.X) f e b (nativeRows r.t)
local notation "obs" => fineBase (D := r.t+1) A' dec mark g L
local notation "mix" => r.v.mixProduct r.p b (univ.map a) (r.t+1)
local notation "splitM" => r.v.mixSplit r.p b (univ.map a) O (r.t+1)
local notation "Hist" => Site (Fin m) c
local notation "Old" => Site (Fin m) j
local notation "obsv" => channelObservations (t := r.t) f a O e b test mark j g L
local notation "sv" => siteView (t := r.t) f a e b test mark g L
local notation "old" => twoWay (t := r.t) f a e b test j
local notation "tgt" => targetData f

variable {W V T M X H : Type} [Fintype W] [Fintype V] [Fintype T] [Fintype M]
    [Fintype X] [Fintype H]
    (d : W → LocalDraw m V T M X H (Site (Fin m) c))
    (model : W → ArrayModel.Kernels m V T M)
    (z : r.Draw → ArrayModel.Outcome m V T M) (pub : r.Draw → W)

local notation "siteK" => (fun y i => LocalDraw.p (d (pub y)) i (LocalDraw.addr (d (pub y)) (z y) i))
local notation "edgeK" => (fun y x i => LocalDraw.q (d (pub y)) i (LocalDraw.pairAddr (d (pub y)) (z y) x i))
local notation "project" => (fun _ : Fin m => prefixBoth (V := Fin m) hc)

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1000000 in
include ha ho hj hg hL in
theorem endgame {C δ τ ε η ξ : ℝ} (hm : 2 ≤ m) (hav : r.v.Accurate δ)
    (hw : r.v.setup.Within C) (hτ : 0 ≤ τ)
    (hjoint : JointVersions mix splitM A' dec mark (O.map b) j g L ε)
    (hmodel : err ((ch).refLaw r.v) z pub (fun t => (model t).law) ≤ 3*ε)
    (hpub : ∀ s, marginal ((ch).law r.v s) pub = marginal ((ch).refLaw r.v) pub)
    (read : SiteArg m r.k r.t g Y → ArrayModel.Outcome m V T M × W)
    (hread : ∀ y : r.Draw, read (obsv y).2 = (z y,pub y))
    (hpriv : ∀ i,
      let S := fun y : r.Draw => (pub y,(z y).1 i,sv i (tgt y),old i (tgt y))
      marginal ((ch).law r.v false) S = marginal ((ch).law r.v true) S)
    (herr : ∀ (F : Fin m → SiteArg m r.k r.t g Y → Old → ℝ)
        (G : Pairs m → PairArg m r.k r.t j Y → Bool → ℝ),
      (∀ i, Version mix (TargetBits.site A' dec j i) (fun z => localSite A' g i (obs z)) (F i)) →
      (∀ i, Version mix (pair A' dec i.val.1 i.val.2)
        (fun z => localPair A' j g (endpoints i)
          ((fun k => TargetBits.site A' dec j k z),obs z)) (G i)) →
      ∀ bit, (∑ y, (ch).law r.v bit y *
        (∑ u, repair (fun i => F i (sv i (tgt y))) (siteK y) project
          (fun x i => G i (localPair A' j g (endpoints i) (x,obs (emb (tgt y)))))
          (edgeK y) τ (fun _ _ _ => False)
          ((fun i => targetPairBit f test i.val (tgt y)),(fun i => old i (tgt y))) u *
          (if u.1 = fun _ => bit then 0 else 1))) ≤ 2*δ + 2*ε)
    (hsmall : 2*δ + 2*ε ≤ ξ/8)
    (hclose : 2*(2*ε + (Fintype.card (Fin m) + Fintype.card (Pairs m) : ℝ)*τ) + 3*ε ≤ η/4) :
    r.v.Extracts m ξ η := by
  have he := aligned f a e ha
  obtain ⟨F,G,hF,hG,hbound⟩ := channel_ref_repair hs f l a O e b test mark he ho
    r.v r.p r.hp r.hP r.hk hf hj hg hjoint
  let P := fun w i => (d (read w).2).p i ((d (read w).2).addr (read w).1 i)
  let Q := fun w x i => (d (read w).2).q i ((d (read w).2).pairAddr (read w).1 x i)
  have hp (w i) : Law (P w i) := (d _).hp _ _
  have hq (w x i) : Law (Q w x i) := (d _).hq _ _
  have hb := hbound Hist project P Q τ hp hq hτ
  let K := fun w => repair (fun i => F i (localSite A' g i w)) (P w) project
    (fun x i => G i (localPair A' j g (endpoints i) (x,w))) (Q w) τ (fun _ _ _ => False)
  let R := fun y : r.Draw => repair (fun i => F i (sv i (tgt y))) (siteK y) project
    (fun x i => G i (localPair A' j g (endpoints i) (x,obs (emb (tgt y)))))
    (edgeK y) τ (fun _ _ _ => False)
    ((fun i => targetPairBit f test i.val (tgt y)),(fun i => old i (tgt y)))
  have hK (w x) : Law (K w x) := by
    have hk := repair_law (fun i => F i (localSite A' g i w)) (P w) project
      (fun y i => G i (localPair A' j g (endpoints i) (y,w))) (Q w) τ
      (fun _ _ _ => False) (hp w) (hq w) x
    rw [show (fun a b : Fin m => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Fin m)) from Subsingleton.elim _ _,
        show (fun a b : Pairs m => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Pairs m)) from Subsingleton.elim _ _] at hk
    exact hk
  have hR (y : r.Draw) : K (obsv y).2 (obsv y).1 = R y := by
    have hl := hL.trans (Nat.le_succ _)
    have trim : trimBase g (obsv y).2 = (obsv y).2 :=
      Prod.ext (restrict_public_eq A' dec (le_refl g) (hg.trans hl) _) rfl
    have hS (i) : localSite A' g i (obsv y).2 = sv i (tgt y) := by
      rw [← trim]
      exact retained_site f a O e b test mark he le_rfl hg hl i y
    have hE (x : Fin m → Old) (i : Pairs m) : localPair A' j g (endpoints i) (x,(obsv y).2) =
        localPair A' j g (endpoints i) (x,obs (emb (tgt y))) := by
      rw [← trim]
      exact retained_pair f a O e b test mark he le_rfl hg hl (hj.trans hg) _ x y
    simp only [K,P,Q,hread,hS,hE]
    rfl
  refine LocalDraw.extracts ch r.v d model obsv read K hK z pub R hm hav hw _ hb hread hR
    hmodel hclose hpub ?_ (fun bit => (herr F G hF hG bit).trans hsmall)
  intro i
  exact repair_private project τ (fun _ _ _ => False) _ _ pub (fun y => (z y).1)
    (fun y i => sv i (tgt y)) (fun y i => old i (tgt y))
    (fun y i => targetPairBit f test i.val (tgt y)) F
    (fun k w t => (d w).p k ((d w).site k t))
    (fun y x k => G k (localPair A' j g (endpoints k) (x,obs (emb (tgt y)))))
    edgeK (fun k w _ => (d w).hp k _) (fun y _ k => (d (pub y)).hq k _) i (hpriv i)

end UniversalClique.Native.Table
