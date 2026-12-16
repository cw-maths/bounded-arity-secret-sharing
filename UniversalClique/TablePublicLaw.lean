module

public import UniversalClique.TableComparison
public import UniversalClique.TableShort

/-!
# The joint public law is independent of the placement

Evaluate public tests on the original setup, undo the probe permutation,
then average over the restricted injection. This permits moving a chosen
short display into a later prefix even when the target slots change.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica RelativeEntropy
open scoped Classical

variable {n d k R s m D L c t : ℕ} {P E X Y Z : Type} [Fintype X]
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (b : FiniteScore.Sample n d k) (T : Finset (Role n d))

def originalDraw (a : FiniteScore.Sample n d k) (w : RecordSpace k X) (g : Probes k t X) :
    MixSpace n d k (t+1) X :=
  ((a,w.2.1,message (T.map a) w),fun i r =>
    let j := align b a i
    match r with
    | none => w.2.2.1 j
    | some u => g u j)

def publicMass (F : MixSpace n d k (t+1) X → Z) (z : Z) : ℝ :=
  ∑ a, (Fintype.card (FiniteScore.Sample n d k) : ℝ)⁻¹ *
    ∑ w, weights v.law w * ∑ g : Probes k t X, probeMass p w.2.1 g *
      (if F (originalDraw b T a w g) = z then 1 else 0)

variable [Fintype P] [Fintype E] (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R)
    (l : ℕ) (e : Layout n d R P E)
    (hp : v.Marginals p) (hP : 2 * (R+1) ≤ Fintype.card P)
    (hk : Fintype.card P + Fintype.card E ≤ k) (hf : Placed s f)

local notation "law" => OutsideChannel.refLaw (channel v p t hp hP hk hs f hf l) v

theorem placement_mass (π : Selection P E k R → RowOrder k t)
    (ht : ∀ q : Selection P E k R, T.map (restrictSample e q) = selected f q)
    (F : MixSpace n d k (t+1) X → Z)
    (hv : PublicOn hs f l (fun y => F (embedChannel e b π y))) :
    marginal law (fun y => F (embedChannel e b π y)) = publicMass v p b T F := by
  funext z
  rw [channel_public_original hs f l v p hp hP hk hf _ hv,publicMass,
    ← selection_restriction e hP hk]
  refine sum_congr rfl fun q _ => congrArg ((Fintype.card (Selection P E k R) : ℝ)⁻¹ * ·)
    (sum_congr rfl fun w _ => congrArg (weights v.law w * ·) ?_)
  symm
  refine Fintype.sum_equiv (reorder (π q)) _ _ fun g => ?_
  rw [reorder_mass,← ht q]
  have he : embedChannel e b π (label q (((w.2.1,w.2.2.1),reorder (π q) g),
      message (T.map (restrictSample e q)) w)) =
      originalDraw b T (restrictSample e q) w g := by
    refine Prod.ext rfl ?_
    funext i j
    cases j with
    | none => rfl
    | some u => simp only [embedChannel,label,originalDraw,reorder,Equiv.coe_fn_mk,
        Equiv.apply_symm_apply]
  rw [he]

variable (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)

def publicPair (c L : ℕ) (z : MixSpace n d k (t+1) X) :=
  (readPublic (TargetBits.publicBits (a.trans b) (assignedTest test a) c z),
    Replica.block (Replica.read (fun _ => mark)) (O.map b) L z)

local notation "bits" => Native.publicBits f (selectDecoder f test)
local notation "ctx" => Table.panel (t := t) e b mark O L

/-- The right side is common to all layouts, prefix sizes and placements.
The displayed panel only needs to be public on the channel where it is used. -/
theorem public_pair_mass (hc : c ≤ t)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (hv : PublicOn hs f l ctx) :
    marginal law (fun y => (bits (Fin.castLE hc) y,ctx y)) =
      publicMass v p b (univ.map a) (publicPair (t := t) b a O test mark c L) := by
  have ht (q : Selection P E k R) : (univ.map a).map (restrictSample e q) = selected f q := by
    rw [map_map,ha q]
    rfl
  have he : (fun y => (bits (Fin.castLE hc) y,ctx y)) =
      fun y => publicPair b a O test mark c L (embedChannel e b (ordinaryOrder t) y) := by
    funext y
    refine Prod.ext ?_ rfl
    have hh := channel_target_agrees f a e b (fun q => ⟨ha q,ht q⟩)
      (TargetBits.publicBits (a.trans b) (assignedTest test a) c)
      (TargetBits.public_visible _ _ _ _) y
    dsimp only [publicPair]
    rw [hh]
    exact (embed_public f a e b test (fun q => ⟨ha q,ht q⟩) (le_refl c) hc y).symm
  rw [he]
  refine placement_mass v p b (univ.map a) hs f l e hp hP hk hf (ordinaryOrder t) ht _ ?_
  rw [← he]
  exact PublicOn.pair _ _ _ ⟨fun j x w =>
    positivePair f (selectDecoder f test) (Fin.castLE hc) j x.2.1 x.1 w,rfl⟩ hv

end UniversalClique.Native.Table
