module

public import UniversalClique.GridRestriction
public import UniversalClique.GridSides

/-!
# Recovering full endpoint records on a fixed prefix

A single endpoint record on the restricted grid stores all past
supports of the original prefix. Its live endpoint can supply both
statuses. Each full prefix record is thus read from just one side of
the restricted grid.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset FiniteScore
open scoped Classical

variable {n D R : ℕ} {Ω Y : Type}

def FullPrefix (d : ℕ) (S : Support 1 R) : Prop :=
  ∀ x ∈ S, Past d x.1 ∨ x.1 = live R 0

variable (m : Marks 1 R Ω Y)

def rowPrefix (d : ℕ) (z : Ω) (S T : Support 1 R) : Option Y :=
  if FullPrefix d S ∧ Old d T then some (m S T z) else none

def colPrefix (d : ℕ) (z : Ω) (S T : Support 1 R) : Option Y :=
  if Old d S ∧ FullPrefix d T then some (m S T z) else none

variable (f : Index n D ↪ Index 1 R) (i : Fin n) (hi : f (live D i) = live R 0)

include hi

private theorem split_full_prefix {d : ℕ} {S : Support 1 R} (h : FullPrefix d S) :
    ∃ (A : Support n D) (U : Prefix R d), Full i A ∧ push f A ∪ U.val = S := by
  let A : Support n D := univ.filter fun x => x.1 = live D i ∧ (live R 0,x.2) ∈ S
  let U : Prefix R d := ⟨S.filter (fun x => Past d x.1), fun _ hx => (mem_filter.mp hx).2⟩
  refine ⟨A,U,fun x hx => Or.inr (mem_filter.mp hx).2.1,?_⟩
  ext x
  rw [mem_union, push, mem_map]
  constructor
  · rintro (⟨y,hy,rfl⟩|hx)
    · obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
      change (f y.1,y.2) ∈ S
      rwa [hy₁,hi]
    · exact (mem_filter.mp hx).1
  intro hx
  rcases h x hx with hp|he
  · exact Or.inr (mem_filter.mpr ⟨hx,hp⟩)
  left
  refine ⟨(live D i,x.2),mem_filter.mpr ⟨mem_univ _,rfl,?_⟩,Prod.ext (hi.trans he.symm) rfl⟩
  change (live R 0,x.2) ∈ S
  rwa [← he,Prod.mk.eta]

theorem prefix_row (d : ℕ) :
    Reads (row (restrictGrid m f d) i i) (rowPrefix m d) := by
  intro x y hxy
  funext S T
  by_cases h : FullPrefix d S ∧ Old d T
  · obtain ⟨A,U,ha,he⟩ := split_full_prefix f i hi h.1
    have ho : Old D (∅ : Support n D) := by simp [Old]
    have hr := congrFun (congrFun hxy A) ∅
    rw [row_self,row_self,ite_eq_left (And.intro ha ho),ite_eq_left (And.intro ha ho),
      Option.some.injEq] at hr
    have hm := congrFun (congrFun hr U) ⟨T,h.2⟩
    have hz : push f ∅ = ∅ := by simp [push]
    simp only [restrictGrid,he,hz,empty_union] at hm
    simp only [rowPrefix,ite_eq_left h,hm]
  simp only [rowPrefix,ite_eq_right h]

theorem prefix_col (d : ℕ) :
    Reads (col (restrictGrid m f d) i i) (colPrefix m d) := by
  intro x y hxy
  funext S T
  by_cases h : Old d S ∧ FullPrefix d T
  · obtain ⟨A,U,ha,he⟩ := split_full_prefix f i hi h.2
    have ho : Old D (∅ : Support n D) := by simp [Old]
    have hr := congrFun (congrFun hxy ∅) A
    rw [col_self,col_self,ite_eq_left (And.intro ho ha),ite_eq_left (And.intro ho ha),
      Option.some.injEq] at hr
    have hm := congrFun (congrFun hr ⟨S,h.1⟩) U
    have hz : push f ∅ = ∅ := by simp [push]
    simp only [restrictGrid,he,hz,empty_union] at hm
    simp only [colPrefix,ite_eq_left h,hm]
  simp only [colPrefix,ite_eq_right h]

end UniversalClique.Grid
