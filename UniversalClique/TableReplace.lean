module

public import UniversalClique.TableRefinement

/-!
# Defining the pair predictor on arbitrary replacement histories

The actual pair observation determines the short display. Extend its
inverse to every input once, using an empty display outside the image.
Read the public and native parts from the physical records and the two
history fields from the supplied tuple, even if it has zero probability.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {n d m k R D t L c g : ℕ} {P E X Y : Type}
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (hc : L ≤ c)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget f e b (nativeRows t)

def supplied (x : Fin m → Site (Fin m) c) (i : Pairs m) (z : TargetData f k t X P E) :=
  localPair A L L (endpoints i) ((fun r => prefixBoth hc (x r)),
    fineBase A dec mark L L (emb z))

def replacement (x : Fin m → Site (Fin m) c) (i : Pairs m) (z : TargetData f k t X P E) :=
  let key := supplied f a e b test mark hc x i z
  if h : ∃ w, pairView (t := t) f a e b test mark L L L i w = key then
    localPanel f a e b test mark (endpoints i) L h.choose
  else fun _ _ => none

theorem replacement_actual (ht : c ≤ t) (i : Pairs m) (z : TargetData f k t X P E) :
    replacement f a e b test mark hc (fun r => twoWay f a e b test c r z) i z =
      localPanel f a e b test mark (endpoints i) L z := by
  have he : supplied f a e b test mark hc (fun r => twoWay f a e b test c r z) i z =
      pairView f a e b test mark L L L i z := by
    simp only [supplied,twoWay,prefixBoth_eq A dec hc (ht.trans t.le_succ),pairView]
  unfold replacement
  simp only [he]
  split
  next h =>
    exact (pair_eq_iff f a e b test mark le_rfl le_rfl ((hc.trans ht).trans t.le_succ)
      i h.choose z).mpr h.choose_spec
  next h => exact (h ⟨z,rfl⟩).elim

theorem replacement_eq
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (ht : SymmetricTests test) (hl : L ≤ g) (hg : g ≤ t) (i : Pairs m)
    {x y : Fin m → Site (Fin m) c} {w w' : Experiment k t R X P E × X}
    (hp : Native.publicBits f (selectDecoder f test) (Fin.castLE hg) w =
      Native.publicBits f (selectDecoder f test) (Fin.castLE hg) w')
    (hn : panel e b mark ((endpoints i).map a) L w = panel e b mark ((endpoints i).map a) L w')
    (hx : ∀ r ∈ endpoints i, x r = y r) :
    replacement f a e b test mark hc x i (targetData f w) =
      replacement f a e b test mark hc y i (targetData f w') := by
  have hsub : ((endpoints i).map a).map b ⊆ (univ.map a).map b :=
    map_subset_map.mpr (map_subset_map.mpr (subset_univ _))
  have h := channel_target_agrees (t := t) f a e b (aligned f a e ha) _
    (see_block (fun _ => mark) hsub (le_refl L))
  have hbase := (h w).symm.trans (hn.trans (h w'))
  rw [map_map] at hbase
  have hkey : supplied f a e b test mark hc x i (targetData f w) =
      supplied f a e b test mark hc y i (targetData f w') := by
    simp only [supplied,localPair,fineBase,restrict_native_eq mark (le_refl L)]
    refine Prod.ext (congrArg (restrictPublic L) (ordered_public f a e b test ha ht hl hg w w' hp))
      (Prod.ext hbase ?_)
    funext r
    by_cases hr : r ∈ endpoints i
    · simp only [ite_eq_left hr,hx r hr]
    simp only [ite_eq_right hr]
  unfold replacement
  rw [hkey]

end UniversalClique.Native.Table
