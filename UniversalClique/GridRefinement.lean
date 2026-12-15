module

public import UniversalClique.GridRestriction
public import UniversalClique.GridSides

/-!
# The two bounds on the information in a restricted grid view

A restricted grid view contains the prefix and its projected sides.
If every other index of the restriction is past at a later depth, then
the original view at that later depth contains the restricted view.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset FiniteScore

variable {n D R : ℕ} {Ω Y : Type}

private theorem split_side (f : Index n D ↪ Index 1 R) (i : Fin n)
    (hi : f (live D i) = live R 0) (d l : ℕ) {S : Support 1 R} (hs : Side 0 d S) :
    ∃ (A : Support n D) (U : Prefix R d), Side i l A ∧ push f A ∪ U.val = S := by
  by_cases h : (live R 0,false) ∈ S
  · have ho : Old d (S.erase (live R 0,false)) := by
      intro x hx
      obtain ⟨hne,hm⟩ := mem_erase.mp hx
      exact (hs x hm).resolve_right hne
    refine ⟨point D i, ⟨_,ho⟩, ?_, ?_⟩
    · exact fun _ hx => Or.inr (mem_singleton.mp hx)
    · rw [push,point,map_singleton]
      change {(f (live D i),false)} ∪ S.erase (live R 0,false) = S
      rw [hi,singleton_union,insert_erase h]
  · have ho : Old d S := by
      intro x hx
      exact (hs x hx).resolve_right (fun he => h (he ▸ hx))
    exact ⟨∅,⟨S,ho⟩,by simp [Side],by simp [push]⟩

theorem coarse_view (m : Marks 1 R Ω Y) (f : Index n D ↪ Index 1 R) (i : Fin n)
    (hi : f (live D i) = live R 0) (d l : ℕ) :
    Reads (view (restrictGrid m f d) i i l) (view m 0 0 d) := by
  intro x y h
  have he := (view_eq _).mp h
  refine (view_eq m).mpr fun S T hv => ?_
  rcases hv with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · obtain ⟨A,U,ha,hu⟩ := split_side f i hi d l hs
    have h' := he A ∅ (Or.inl ⟨ha,by simp [Old]⟩)
    simpa only [restrictGrid,hu,show push f ∅ = ∅ by simp [push],empty_union]
      using congrFun (congrFun h' U) (⟨T,ht⟩ : Prefix R d)
  · obtain ⟨B,V,hb,hv⟩ := split_side f i hi d l ht
    have h' := he ∅ B (Or.inr ⟨by simp [Old],hb⟩)
    simpa only [restrictGrid,hv,show push f ∅ = ∅ by simp [push],empty_union]
      using congrFun (congrFun h' (⟨S,hs⟩ : Prefix R d)) V

theorem fine_view (m : Marks 1 R Ω Y) (f : Index n D ↪ Index 1 R) (i : Fin n)
    (hi : f (live D i) = live R 0) (d l : ℕ) {k : ℕ} (hd : d ≤ k)
    (hf : ∀ x, x ≠ live D i → Past k (f x)) :
    Reads (view m 0 0 k) (view (restrictGrid m f d) i i l) := by
  have past {x : Index n D} (hx : Past l x) : Past k (f x) := by
    apply hf
    intro h
    obtain ⟨r,hr,_⟩ := hx
    simp [h,live] at hr
  have old {A : Support n D} (ha : Old l A) (U : Prefix R d) :
      Old k (push f A ∪ U.val) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a,ha',rfl⟩ := mem_map.mp hx
      exact past (ha a ha')
    · exact old_mono hd U.property x hx
  have side {A : Support n D} (ha : Side i l A) (U : Prefix R d) :
      Side 0 k (push f A ∪ U.val) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a,ha',rfl⟩ := mem_map.mp hx
      rcases ha a ha' with hp | rfl
      · exact Or.inl (past hp)
      · exact Or.inr (Prod.ext hi rfl)
    · exact Or.inl (old_mono hd U.property x hx)
  intro x y h
  refine (view_eq _).mpr fun S T hv => ?_
  funext U V
  apply (view_eq m).mp h (push f S ∪ U.val) (push f T ∪ V.val)
  rcases hv with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Or.inl ⟨side hs U,old ht V⟩
  · exact Or.inr ⟨old hs U,side ht V⟩

end UniversalClique.Grid
