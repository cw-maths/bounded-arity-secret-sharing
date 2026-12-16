module

public import UniversalClique.ActualRepair
public import UniversalClique.OutsideDecoder

/-!
# Using one repair rule on the channel output

The retained data determine the local arguments used on actual target
data, even for a hypothetical tuple of replacement site histories.
The public probes can be truncated before either local lookup.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset Grid Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {n m d k R D t c j g r : ℕ} {P E X Y : Type}
  (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d) (B : Finset (Role n d))
  (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
  (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "ch" => embedChannel e b (ordinaryOrder t)
local notation "L" => embedTarget f e b (nativeRows t)

def trimBase (j : ℕ) (w : SiteArg m k t g Y) : SiteArg m k t j Y :=
  (restrictPublic j w.1,w.2)

variable (he : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
    (univ.map a).map (restrictSample e q) = selected f q)

include he in
private theorem retained_local (S : Finset (Fin k)) (hS : S ⊆ (univ.map a).map b)
    (hj : j ≤ g) (hg : g ≤ t+1) (hc : c ≤ r) (y : Experiment k t R X P E × X) :
    let w := trimBase j (retainedBase a B b test mark g r (ch y))
    let w' := fineBase A dec mark j r (L (targetData f y))
    w.1 = w'.1 ∧ restrictNative S c w.2 = restrictNative S c w'.2 := by
  have hsub : S ⊆ (univ.map a ∪ B).map b := hS.trans (map_subset_map.mpr subset_union_left)
  dsimp only [trimBase,retainedBase,fineBase]
  rw [restrict_public_eq A dec hj hg,restrict_active _ _ _ hsub,
    restrict_native_eq mark hc,restrict_native_eq mark hc]
  exact ⟨channel_target_agrees f a e b he _ (public_visible A dec _ j) y,
    channel_target_agrees f a e b he _ (see_block _ hS le_rfl) y⟩

include he in
theorem retained_site (hj : j ≤ g) (hg : g ≤ r) (hr : r ≤ t+1)
    (i : Fin m) (y : Experiment k t R X P E × X) :
    localSite A j i (trimBase j (retainedBase a B b test mark g r (ch y))) =
      siteView f a e b test mark j r i (targetData f y) := by
  have hS : {A i} ⊆ (univ.map a).map b := by
    rw [map_map,singleton_subset_iff]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨h₁,h₂⟩ := retained_local f a B e b test mark he _ hS hj (hg.trans hr) (hj.trans hg) y
  exact Prod.ext h₁ h₂

include he in
theorem retained_pair (hj : j ≤ g) (hg : g ≤ r) (hr : r ≤ t+1) (hc : c ≤ r)
    (S : Finset (Fin m)) (x : Fin m → Site (Fin m) c) (y : Experiment k t R X P E × X) :
    localPair A c j S (x,trimBase j (retainedBase a B b test mark g r (ch y))) =
      localPair A c j S (x,fineBase A dec mark j r (L (targetData f y))) := by
  have hS : S.map A ⊆ (univ.map a).map b := by
    rw [map_map]
    exact map_subset_map.mpr (subset_univ _)
  obtain ⟨h₁,h₂⟩ := retained_local f a B e b test mark he _ hS hj (hg.trans hr) hc y
  exact Prod.ext (congrArg (restrictPublic c) h₁) (Prod.ext h₂ rfl)

end UniversalClique.Native
