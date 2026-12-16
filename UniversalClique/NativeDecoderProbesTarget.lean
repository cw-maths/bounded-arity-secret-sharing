module

public import UniversalClique.NativeDecoderProbesReplica
public import UniversalClique.TargetBits
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Identifying the decoder lists on the two presentations of the split law

Rotate only the ordinary roles so the positive copies start at native
row one. Row zero stays fixed on synthetic roles. The ordered replica
decoder is constant on the unused lower triangle. Its extra entries
at each site therefore carry no additional information.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteSetup Replica
open scoped Classical

variable {k n d D R b c : ℕ} {P E X Z : Type}

def ordinaryOrder (t : ℕ) (q : Selection P E k R) : RowOrder k t :=
  fun i => if ∃ x : P, q.1 (.inl x) = i then (finRotate (t+1)).symm else Equiv.refl _

theorem ordinaryOrder_succ (t : ℕ) (q : Selection P E k R) (i : P) (r : Fin t) :
    ordinaryOrder t q (q.1 (.inl i)) r.succ = r.castSucc := by
  rw [ordinaryOrder,ite_eq_left (show ∃ x : P, q.1 (.inl x) = q.1 (.inl i) from ⟨i,rfl⟩)]
  exact (finRotate (t+1)).symm_apply_eq.mpr (finRotate_of_lt r.isLt).symm

theorem ordinaryOrder_synthetic (t : ℕ) (q : Selection P E k R) (i : E) :
    ordinaryOrder t q (q.1 (.inr i)) = Equiv.refl _ := by
  rw [ordinaryOrder,ite_eq_right]
  rintro ⟨x,h⟩
  cases q.1.injective h

def paddedPublic (G : PublicBits n b) : TargetBits.Public (Fin n) b :=
  fun i j r s => if i = j then none else some (G i j r s)

def paddedSite (i : Fin n) (U : SiteBits n c) : TargetBits.Site (Fin n) c :=
  fun j r => if i = j then none else if i < j then some (U j r,false) else some (false,U j r)

def readPublic (G : TargetBits.Public (Fin n) b) : PublicBits n b :=
  fun i j r s => if i < j then (G i j r s).getD false else false

def readSite (i : Fin n) (U : TargetBits.Site (Fin n) c) : SiteBits n c :=
  fun j r => if i < j then ((U j r).getD (false,false)).1 else ((U j r).getD (false,false)).2

variable [Fintype X] [Inhabited Z] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (t : ℕ) (r : ℝ → Z) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)
  (g : DecoderFamily n k R P E X) (hb : b ≤ t) (hc : c ≤ t)
  (q : Selection P E k R) (z : SplitSpace k (t+1) X)

def orderedTest (i j : Fin n) (w : X × X) (x y : X) : Bool :=
  if i < j then g i j q (w.1,w.2,x,y) else false

theorem replicaJoint_direct (h : Fin b → Fin t) (u : Fin c → Fin t) (π : RowOrder k t) :
    replicaJoint v p t r hd f l g h u q π z =
      decoderJoint v p t r hd f l g h u
        (label q (((z.1.1,fun i => z.2 i none),reorder π (repProbes z)),z.1.2)) :=
  jointOnInputs_eq v p t r hd f l g h u q (((z.1.1,fun i => z.2 i none),reorder π (repProbes z)),z.1.2)

local notation "J" => replicaJoint v p t r hd f l g (Fin.castLE hb) (Fin.castLE hc)
  q (ordinaryOrder t q) z

omit [Fintype X] [Inhabited Z] in
private theorem probe_at (i : Fin n) (a : Fin b) :
    reorder (ordinaryOrder t q) (repProbes z) (Fin.castLE hb a).succ (selectedKey f q i).val =
      z.2 ((keyTargets q.1 f q.2) i) (some (Fin.castLE (hb.trans t.le_succ) a)) := by
  change z.2 ((keyTargets q.1 f q.2) i) (some (ordinaryOrder t q (q.1 (.inl (q.2 (target f i)))) _)) = _
  rw [ordinaryOrder_succ]
  rfl

theorem replica_public_bits :
    TargetBits.publicBits (keyTargets q.1 f q.2) (orderedTest g q) b z = paddedPublic J.1.2 := by
  rw [replicaJoint_direct]
  funext i j a a'
  simp only [decoderJoint,probedPublic,publicBits,label,Prod.mk.eta,positivePair,
    probe_at t f hb q z,TargetBits.publicBits,dite_eq_left (hb.trans t.le_succ),
    paddedPublic,orderedTest]
  by_cases h : i = j <;> simp [h]

theorem replica_site_bits (i : Fin n) :
    TargetBits.site (keyTargets q.1 f q.2) (orderedTest g q) c i z = paddedSite i (J.2.2.2.1 i) := by
  rw [replicaJoint_direct]
  funext j a
  simp only [decoderJoint,siteBits,label,Prod.mk.eta,mixedPair,probe_at t f hc q z,
    TargetBits.site,dite_eq_left (hc.trans t.le_succ),paddedSite,orderedTest]
  rcases lt_trichotomy i j with he|he|he
  · simp only [ite_eq_right he.ne,ite_eq_left he,ite_eq_right he.not_gt]
    rfl
  · simp [he]
  simp only [ite_eq_right he.ne',ite_eq_left he,ite_eq_right he.not_gt]
  rfl

theorem replica_pair_bit (i j : Fin n) :
    TargetBits.pair (keyTargets q.1 f q.2) (orderedTest g q) i j z = J.2.2.2.2 i j := by
  rw [replicaJoint_direct]
  rfl

theorem replica_public_reads :
    readPublic (TargetBits.publicBits (keyTargets q.1 f q.2) (orderedTest g q) b z) = J.1.2 := by
  rw [replica_public_bits v p t r hd f l g hb hc q z,replicaJoint_direct]
  funext i j a a'
  by_cases h : i < j
  · simp only [readPublic,paddedPublic,ite_eq_left h,ite_eq_right h.ne,Option.getD_some]
  simp only [readPublic,decoderJoint,probedPublic,publicBits,positivePair,ite_eq_right h]

theorem replica_site_reads (i : Fin n) :
    readSite i (TargetBits.site (keyTargets q.1 f q.2) (orderedTest g q) c i z) = J.2.2.2.1 i := by
  rw [replica_site_bits v p t r hd f l g hb hc q z i,replicaJoint_direct]
  funext j a
  rcases lt_trichotomy i j with he|he|he
  · simp only [readSite,paddedSite,ite_eq_right he.ne,ite_eq_left he,Option.getD_some]
  · simp [he,readSite,paddedSite,decoderJoint,siteBits,mixedPair]
  simp only [readSite,paddedSite,ite_eq_right he.ne',ite_eq_right he.not_gt,Option.getD_some]

end UniversalClique.Native
