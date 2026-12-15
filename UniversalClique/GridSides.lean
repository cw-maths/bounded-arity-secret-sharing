module

public import UniversalClique.GridView

/-!
# Full records of the separate endpoints

A row record uses any past roles and just the selected live row,
with either status available there. A column record does the same
for its live column. A fixed slot names the live endpoint so that
different endpoints have a common record format.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset
open scoped Classical

variable {n D : ℕ} {Ω Y : Type}

def Full (i : Fin n) (S : Support n D) : Prop :=
  ∀ x ∈ S, Past D x.1 ∨ x.1 = live D i

variable (m : Marks n D Ω Y)

def row (i₀ i : Fin n) (z : Ω) (S T : Support n D) : Option Y :=
  if Full i₀ S ∧ Old D T then some (m (rename (permute D (Equiv.swap i₀ i)) S) T z)
  else none

def col (j₀ j : Fin n) (z : Ω) (S T : Support n D) : Option Y :=
  if Old D S ∧ Full j₀ T then some (m S (rename (permute D (Equiv.swap j₀ j)) T) z)
  else none

private theorem same_map {α β : Type} {S : Finset α} {p q : α ↪ β}
    (h : ∀ x ∈ S, p x = q x) : S.map p = S.map q := by
  ext y
  rw [mem_map,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(h x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,h x hx⟩

private theorem fixed_old (π : Equiv.Perm (Fin n)) {S : Support n D} (h : Old D S) :
    rename (permute D π) S = S := by
  refine Eq.trans ?_ (map_refl (s := S))
  exact same_map fun x hx => Prod.ext (permute_past π (h x hx)) rfl

private theorem live_slot (π : Equiv.Perm (Fin n)) (i₀ i : Fin n)
    {S : Support n D} (h : Full i₀ S) :
    rename (permute D π) (rename (permute D (Equiv.swap i₀ i)) S) =
      rename (permute D (Equiv.swap i₀ (π i))) S := by
  rw [rename, rename, rename, map_map]
  refine same_map fun x hx => Prod.ext ?_ rfl
  change permute D π (permute D (Equiv.swap i₀ i) x.1) = permute D (Equiv.swap i₀ (π i)) x.1
  rcases h x hx with hp|he
  · rw [permute_past _ hp, permute_past _ hp, permute_past _ hp]
  · rw [he, permute_live, permute_live, permute_live, Equiv.swap_apply_left, Equiv.swap_apply_left]

private theorem slot_self (i : Fin n) (S : Support n D) :
    rename (permute D (Equiv.swap i i)) S = S := by
  refine Eq.trans ?_ (map_refl (s := S))
  refine same_map fun x _ => Prod.ext ?_ rfl
  change permute D (Equiv.swap i i) x.1 = x.1
  rcases x with ⟨⟨_|d,k⟩,t⟩ <;> simp [permute, live]

theorem row_self (i : Fin n) (z : Ω) (S T : Support n D) :
    row m i i z S T = if Full i S ∧ Old D T then some (m S T z) else none := by
  rw [row, slot_self]

theorem col_self (j : Fin n) (z : Ω) (S T : Support n D) :
    col m j j z S T = if Old D S ∧ Full j T then some (m S T z) else none := by
  rw [col, slot_self]

variable (π τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm Ω)
  (hm : ∀ S T z, m S T (σ z) = m (rename (permute D π) S) (rename (permute D τ) T) z)

include hm

theorem row_perm (i₀ i : Fin n) (z : Ω) : row m i₀ i (σ z) = row m i₀ (π i) z := by
  funext S T
  by_cases h : Full i₀ S ∧ Old D T
  · rw [row,row,ite_eq_left h,ite_eq_left h,hm,live_slot π i₀ i h.1,fixed_old τ h.2]
  · simp only [row, ite_eq_right h]

theorem col_perm (j₀ j : Fin n) (z : Ω) : col m j₀ j (σ z) = col m j₀ (τ j) z := by
  funext S T
  by_cases h : Old D S ∧ Full j₀ T
  · rw [col,col,ite_eq_left h,ite_eq_left h,hm,fixed_old π h.1,live_slot τ j₀ j h.2]
  · simp only [col, ite_eq_right h]

end UniversalClique.Grid
