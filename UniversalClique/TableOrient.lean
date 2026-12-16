module

public import UniversalClique.OutsideDecoder

/-!
# Reading ordered decoder marks from a single orientation

The replica display uses ordered pairs. For symmetric physical tests
the missing public entry is obtained by interchanging both the targets
and the copy indices. The two mixed answers at a site agree pointwise.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica FiniteScore FiniteSetup
open scoped Classical

variable {n m d k R D t c L : ℕ} {P E X : Type}
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d) (e : Layout n d R P E)
    (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (ht : SymmetricTests test)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget f e b (nativeRows t)

include ha in
theorem aligned (q : Selection P E k R) :
    a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (univ.map a).map (restrictSample e q) = selected f q := by
  refine ⟨ha q,?_⟩
  rw [map_map,ha]
  rfl

include ht in
private theorem swap_test (i j : Fin m) (z : FiniteScore.Sample n d k × X × X) (x y : X) :
    dec i j z x y = dec j i z y x := ht _ _ _ _ _ _ _

include ha ht

theorem ordered_public (hL : L ≤ c) (hc : c ≤ t) :
    Reads (Native.publicBits f (selectDecoder f test) (Fin.castLE hc))
      (fun y => TargetBits.publicBits A dec L (emb (targetData f y))) := by
  intro y y' he
  let z := emb (targetData f y)
  let z' := emb (targetData f y')
  have h := (embed_public f a e b test (aligned f a e ha) (le_refl c) hc y).trans
    (he.trans (embed_public f a e b test (aligned f a e ha) (le_refl c) hc y').symm)
  have hh : readPublic (TargetBits.publicBits A dec c z) =
      readPublic (TargetBits.publicBits A dec c z') := h
  have hd := hc.trans t.le_succ
  change TargetBits.publicBits A dec L z = TargetBits.publicBits A dec L z'
  rw [← TargetBits.restrict_public_eq A dec hL hd,← TargetBits.restrict_public_eq A dec hL hd]
  apply congrArg (TargetBits.restrictPublic L)
  have upper (i j : Fin m) (hij : i < j) (r s : Fin c) :
      TargetBits.publicBits A dec c z i j r s = TargetBits.publicBits A dec c z' i j r s := by
    have H := congrFun (congrFun (congrFun (congrFun hh i) j) r) s
    simp only [readPublic,ite_eq_left hij,TargetBits.publicBits,dite_eq_left hd,
      ite_eq_right hij.ne,Option.getD_some] at H
    simp only [TargetBits.publicBits,dite_eq_left hd,ite_eq_right hij.ne,H]
  funext i j r s
  change TargetBits.publicBits A dec c z i j r s = TargetBits.publicBits A dec c z' i j r s
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact upper i j hij r s
  · simp [TargetBits.publicBits,hd]
  have H := upper j i hij s r
  simp only [TargetBits.publicBits,dite_eq_left hd,ite_eq_right hij.ne,ite_eq_right hij.ne'] at H ⊢
  rw [swap_test a test ht i j,swap_test a test ht i j]
  exact H

/-- A fixed site prediction target on the product experiment, independent
of the template, layout and number of ordinary or synthetic roles. -/
def bothBits (f : Slots m D ↪ Slots 1 R) (test : PhysicalTests k X) (L : ℕ)
    (i : Fin m) (z : TargetData f k t X P E) : TargetBits.Site (Fin m) L :=
  fun j r => if i = j then none else
    let v := targetSiteBits f test L i z j r
    some (v,v)

theorem twoWay_eq (hL : L ≤ t) (i : Fin m) :
    twoWay (t := t) f a e b test L i = bothBits f test L i := by
  funext z j r
  have hread : readSite i (twoWay f a e b test L i z) = targetSiteBits f test L i z :=
    embed_site f a e b test (aligned f a e ha) (le_refl L) hL i z
  unfold bothBits
  rw [← hread]
  by_cases h : i = j
  · simp [twoWay,TargetBits.site,h]
  simp only [readSite,twoWay,TargetBits.site,dite_eq_left (hL.trans t.le_succ),
    ite_eq_right h,Option.getD_some]
  rw [swap_test a test ht j i]
  simp

theorem ordered_site (hL : L ≤ t) (i : Fin m) :
    Reads (Native.siteBits f (selectDecoder f test) (Fin.castLE hL) i)
      (fun y => twoWay f a e b test L i (targetData f y)) := by
  rw [twoWay_eq f a e b test ha ht hL]
  intro y y' he
  funext j r
  simp only [bothBits,targetSiteBits_eq f test hL,he]

end UniversalClique.Native.Table
