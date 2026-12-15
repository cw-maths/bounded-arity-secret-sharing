module

public import UniversalClique.GridIndex

/-!
# Visible supports for projected row and column records

A coordinate marked false contributes its projected value. A coordinate
marked true contributes its full value. A visible pair of supports uses
the past layers together with at most one projected live endpoint.
-/

@[expose] public section

namespace UniversalClique.Grid

open Finset

abbrev Support (n D : ℕ) := Finset (Index n D × Bool)

variable {n D : ℕ}

def Old (d : ℕ) (S : Support n D) : Prop := ∀ x ∈ S, Past d x.1

def Side (i : Fin n) (d : ℕ) (S : Support n D) : Prop :=
  ∀ x ∈ S, Past d x.1 ∨ x = (live D i,false)

def Visible (i j : Fin n) (d : ℕ) (S T : Support n D) : Prop :=
  (Side i d S ∧ Old d T) ∨ (Old d S ∧ Side j d T)

def point (D : ℕ) (i : Fin n) : Support n D := {(live D i,false)}

def rename (π : Equiv.Perm (Index n D)) (S : Support n D) : Support n D :=
  S.map (Equiv.prodCongr π (Equiv.refl Bool)).toEmbedding

variable {i j : Fin n} {d e : ℕ} {S T : Support n D}

theorem old_mono (h : d ≤ e) (hs : Old d S) : Old e S :=
  fun x hx => past_mono h (hs x hx)

theorem side_mono (h : d ≤ e) (hs : Side i d S) : Side i e S :=
  fun x hx => (hs x hx).imp_left (past_mono h)

theorem visible_mono (h : d ≤ e) (hv : Visible i j d S T) : Visible i j e S T := by
  rcases hv with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Or.inl ⟨side_mono h hs,old_mono h ht⟩
  · exact Or.inr ⟨old_mono h hs,side_mono h ht⟩

theorem rename_point (π : Equiv.Perm (Fin n)) (D : ℕ) (i : Fin n) :
    rename (permute D π) (point D i) = point D (π i) := by
  rw [rename,point,map_singleton,point]
  change ({(permute D π (live D i),false)} : Support n D) = _
  rw [permute_live]

theorem perm_old (π : Equiv.Perm (Fin n)) (hs : Old d S) :
    Old d (rename (permute D π) S) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change Past d (permute D π y.1)
  rw [permute_past π (hs y hy)]
  exact hs y hy

theorem perm_side (π : Equiv.Perm (Fin n)) (hs : Side i d S) :
    Side (π i) d (rename (permute D π) S) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  rcases hs y hy with h|rfl
  · left
    change Past d (permute D π y.1)
    rw [permute_past π h]
    exact h
  · exact Or.inr (Prod.ext (permute_live D π i) rfl)

theorem perm_visible (π τ : Equiv.Perm (Fin n)) (hv : Visible i j d S T) :
    Visible (π i) (τ j) d (rename (permute D π) S) (rename (permute D τ) T) := by
  rcases hv with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Or.inl ⟨perm_side π hs,perm_old τ ht⟩
  · exact Or.inr ⟨perm_old π hs,perm_side τ ht⟩

theorem rename_inverse (π : Equiv.Perm (Fin n)) (S : Support n D) :
    rename (permute D π.symm) (rename (permute D π) S) = S := by
  have h : (Equiv.prodCongr (permute D π) (Equiv.refl Bool)).toEmbedding.trans
      (Equiv.prodCongr (permute D π.symm) (Equiv.refl Bool)).toEmbedding =
      Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro x
    refine Prod.ext ?_ rfl
    change (permute D π).symm ((permute D π) x.1) = x.1
    exact Equiv.symm_apply_apply _ _
  rw [rename,rename,map_map,h]
  simp

end UniversalClique.Grid
