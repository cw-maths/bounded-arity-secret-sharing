module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Moving fresh row and column indices into a larger base

Live coordinates carry no layer label. A permutation of the live
indices fixes every past layer. Given one distinguished live index,
the exchange with a fresh layer moves all the other live indices
into the enlarged base.
-/

@[expose] public section

namespace UniversalClique.Grid

abbrev Index (n D : ℕ) := Option (Fin D) × Fin n

variable {n D : ℕ}

def live (D : ℕ) (i : Fin n) : Index n D := (none,i)

def Past (d : ℕ) (x : Index n D) : Prop := ∃ r : Fin D, x.1 = some r ∧ r.val < d

def permute (D : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Index n D) where
  toFun x := if x.1 = none then live D (π x.2) else x
  invFun x := if x.1 = none then live D (π.symm x.2) else x
  left_inv := by rintro ⟨_|r,j⟩ <;> simp [live]
  right_inv := by rintro ⟨_|r,j⟩ <;> simp [live]

def exchange (i : Fin n) (d : Fin D) : Equiv.Perm (Index n D) where
  toFun x := if x.2 = i then x else (Equiv.swap none (some d) x.1,x.2)
  invFun x := if x.2 = i then x else (Equiv.swap none (some d) x.1,x.2)
  left_inv := by
    rintro ⟨r,j⟩
    by_cases h : j = i <;> simp [h]
  right_inv := by
    rintro ⟨r,j⟩
    by_cases h : j = i <;> simp [h]

theorem past_mono {x : Index n D} {d e : ℕ} (h : d ≤ e) (hx : Past d x) : Past e x := by
  obtain ⟨r,hr,hd⟩ := hx
  exact ⟨r,hr,hd.trans_le h⟩

theorem permute_live (D : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permute D π (live D i) = live D (π i) := by
  simp [permute, live]

theorem permute_past (π : Equiv.Perm (Fin n)) {d : ℕ} {x : Index n D} (hx : Past d x) :
    permute D π x = x := by
  obtain ⟨r,hr,_⟩ := hx
  simp [permute, hr]

theorem exchange_live (i : Fin n) (d : Fin D) :
    exchange i d (live D i) = live D i := by
  simp [exchange, live]

theorem exchange_past (i : Fin n) (d : Fin D) {x : Index n D} (hx : Past d.val x) :
    exchange i d x = x := by
  obtain ⟨r,hr,hd⟩ := hx
  have hne : r ≠ d := (Fin.lt_def.mpr hd).ne
  have hf : Equiv.swap none (some d) x.1 = x.1 := by
    rw [hr]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
  simp [exchange, hf]

theorem exchange_other (i : Fin n) (d : Fin D) {j : Fin n} (hne : i ≠ j) :
    Past (d.val+1) (exchange i d (live D j)) := by
  refine ⟨d, ?_, Nat.lt_succ_self _⟩
  simp [exchange, live, hne.symm]

end UniversalClique.Grid
