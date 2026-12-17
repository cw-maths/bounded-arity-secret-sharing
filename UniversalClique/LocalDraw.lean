module

public import UniversalClique.PrivateArray
public import UniversalClique.JointDecoder
public import UniversalClique.FiniteArray

/-!
# Realizing the two decoder stages in the array model

At a fixed public observation, a site kernel can inspect its entire
vector of arms. The pair kernel reads both sites, their histories and
the pair label. Store tables for the two kernels in vertices and labels.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open ArrayModel Replica.TargetBits Selective

structure LocalDraw (m : ℕ) (V A L X H Y : Type) [Fintype Y] where
  site : Fin m → ArrayModel.Site m V A → X
  edge : Pairs m → ArrayModel.Site m V A → ArrayModel.Site m V A → L → Y → Y → H
  p : Fin m → X → Y → ℝ
  q : Pairs m → H → Bool → ℝ
  hp : ∀ i x, Law (p i x)
  hq : ∀ j h, Law (q j h)

namespace LocalDraw

open Finset hiding attach
open RelativeEntropy FiniteScore ArmRepair PrivateTable
open scoped Classical

abbrev Answers (m : ℕ) (Y : Type) := (Pairs m → Bool) × (Fin m → Y)

variable {m : ℕ} {V A L X H Y : Type} [Fintype Y]
    (d : LocalDraw m V A L X H Y)

local notation "Raw" => Outcome m V A L
local notation "Full" => Outcome m (V × (X → Y)) A (L × (H → Bool))
local notation "Rec" => ArrayModel.Site m (V × (X → Y)) A
local notation "upper" => (fun j : Fin m × Fin m => Prod.fst j < Prod.snd j)

def addr (z : Raw) (i : Fin m) := d.site i (z.1 i)

def pairAddr (z : Raw) (y : Fin m → Y) (j : Pairs m) :=
  d.edge j (z.1 j.val.1) (z.1 j.val.2) (z.2 j.val) (y j.val.1) (y j.val.2)

def coarse (z : Raw) :=
  stages (fun i => d.p i (d.addr z i)) (fun y j => d.q j (d.pairAddr z y j))

theorem coarse_law (z : Raw) : Law (d.coarse z) := by
  have h := stages_law (fun i => d.p i (d.addr z i))
    (fun y j => d.q j (d.pairAddr z y j)) (fun i => d.hp i _) (fun _ j => d.hq j _)
  rw [show (fun a b : Fin m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin m)) from Subsingleton.elim _ _,
      show (fun a b : Pairs m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Pairs m)) from Subsingleton.elim _ _] at h
  exact h

def bare (r : Rec) : ArrayModel.Site m V A := (r.1.1,r.2)

def history (i : Fin m) (r : Rec) := r.1.2 (d.site i (bare r))

def read (j : Pairs m) (r s : Rec) (l : L × (H → Bool)) :=
  l.2 (d.edge j (bare r) (bare s) l.1 (d.history j.val.1 r) (d.history j.val.2 s))

def decoder : ArrayModel.Decoder m (V × (X → Y)) A (L × (H → Bool)) :=
  fun i k r s l => if h : i < k then d.read ⟨(i,k),h⟩ r s l
    else if h : k < i then d.read ⟨(k,i),h⟩ s r l else false

variable [Fintype X] [Fintype H]

def tables (z : Raw) := encode upper d.p d.q (d.addr z) (d.pairAddr z)

def emit (u : Answers m Y × Raw) := marginal (d.tables u.2 u.1) (withSeeds u.2)

theorem tables_law (z : Raw) (u : Answers m Y) : Law (d.tables z u) := by
  have h := encode_law upper d.p d.q (d.addr z) (d.pairAddr z) d.hp d.hq u
  rw [show (fun a b : Fin m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin m)) from Subsingleton.elim _ _,
      show (fun a b : Fin m × Fin m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin m × Fin m)) from Subsingleton.elim _ _] at h
  exact h

theorem reads (z : Raw) (u : Answers m Y) (t : Seeds m (X → Y) (H → Bool))
    (ht : d.tables z u t ≠ 0) (i k : Fin m) (hne : i ≠ k) :
    ∃ j, (tests d.decoder).answer i k (withSeeds z t) = u.1 j := by
  have h := PrivateTable.decode upper d.p d.q (d.addr z) (d.pairAddr z) u t ht
  have eq := congrArg Prod.fst h
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · refine ⟨⟨(i,k),hlt⟩,?_⟩
    simp only [tests,decoder,dite_eq_left hlt,label,min_eq_left hlt.le,max_eq_right hlt.le]
    exact congrFun eq ⟨(i,k),hlt⟩
  · refine ⟨⟨(k,i),hlt⟩,?_⟩
    simp only [tests,decoder,dite_eq_right hlt.not_gt,dite_eq_left hlt,label,
      min_eq_right hlt.le,max_eq_left hlt.le]
    exact congrFun eq ⟨(k,i),hlt⟩

variable [Fintype V] [Fintype A] [Fintype L]

theorem emit_law (u : Answers m Y × Raw) : Law (d.emit u) :=
  ⟨marginal_nonneg (d.tables_law _ _).nn _,(total _ _).trans (d.tables_law _ _).norm⟩

def model (b : Kernels m V A L) : Kernels m (V × (X → Y)) A (L × (H → Bool)) :=
  b.seeded (fun i => independent (d.p i)) (padded upper d.q)
    (fun i => independent_law _ (d.hp i)) (padded_law upper _ d.hq)

theorem reference (b : Kernels m V A L) :
    push d.emit (attach b.law d.coarse) = (d.model b).law := by
  unfold model
  rw [← Kernels.seeded_law]
  funext w
  rw [push,Fintype.sum_prod_type,sum_comm,push]
  refine sum_congr rfl fun z _ => ?_
  simp only [attach,emit,marginal,mul_sum, mul_ite,mul_zero]
  rw [sum_comm]
  have eq : push (d.tables z) (d.coarse z) =
      Kernels.seedLaw (fun i => independent (d.p i)) (padded upper d.q) := by
    have h := encode_reference upper d.p d.q (d.addr z) (d.pairAddr z) d.hp d.hq
    rw [show (fun a b : Fin m × Fin m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin m × Fin m)) from Subsingleton.elim _ _] at h
    exact h
  rw [← eq]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : withSeeds z t = w
  · simp only [ite_eq_left h,push,mul_sum,mul_assoc]
  simp [h]

end LocalDraw
end UniversalClique
