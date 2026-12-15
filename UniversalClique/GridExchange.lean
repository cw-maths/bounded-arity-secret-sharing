module

public import UniversalClique.GridVisible

/-!
# Exposing the other edges of a rectangle

The two exchanges keep the tested pair and the current projected
records fixed. Every other pair has at least one endpoint moved into
the new layer. Its edge and its old predictor can therefore be read
from the enlarged projected records.
-/

@[expose] public section

namespace UniversalClique.Grid

open Finset

variable {n D : ℕ} {i j a b : Fin n} {S T : Support n D}

private theorem fixed_side (d : Fin D) (h : Side i d.val S) :
    rename (exchange i d) S = S := by
  have hf (x : Index n D × Bool) (hx : x ∈ S) :
      (Equiv.prodCongr (exchange i d) (Equiv.refl Bool)).toEmbedding x = x := by
    rcases h x hx with hp|rfl
    · exact Prod.ext (exchange_past i d hp) rfl
    · exact Prod.ext (exchange_live i d) rfl
  ext x
  rw [rename, mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hf y hy]
  · exact fun hx => ⟨x,hx,hf x hx⟩

theorem fix_point (i : Fin n) (d : Fin D) :
    rename (exchange i d) (point D i) = point D i :=
  fixed_side d (fun _ hx => Or.inr (mem_singleton.mp hx))

theorem fix_visible (d : Fin D) (hv : Visible i j d.val S T) :
    rename (exchange i d) S = S ∧ rename (exchange j d) T = T := by
  rcases hv with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact ⟨fixed_side d hs, fixed_side d (fun x hx => Or.inl (ht x hx))⟩
  · exact ⟨fixed_side d (fun x hx => Or.inl (hs x hx)), fixed_side d ht⟩

private theorem expose_old (i : Fin n) (d : Fin D) (h : Old d.val S) :
    Old (d.val+1) (rename (exchange i d) S) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change Past (d.val+1) (exchange i d y.1)
  rw [exchange_past i d (h y hy)]
  exact past_mono (Nat.le_succ _) (h y hy)

private theorem expose_side (i : Fin n) (d : Fin D) (h : Side a d.val S) :
    Side i (d.val+1) (rename (exchange i d) S) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  rcases h y hy with hp|rfl
  · left
    change Past (d.val+1) (exchange i d y.1)
    rw [exchange_past i d hp]
    exact past_mono (Nat.le_succ _) hp
  by_cases he : i = a
  · subst a
    exact Or.inr (Prod.ext (exchange_live i d) rfl)
  · exact Or.inl (exchange_other i d he)

theorem expose (i j : Fin n) (d : Fin D) (hv : Visible a b d.val S T) :
    Visible i j (d.val+1) (rename (exchange i d) S) (rename (exchange j d) T) := by
  rcases hv with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact Or.inl ⟨expose_side i d hs, expose_old j d ht⟩
  · exact Or.inr ⟨expose_old i d hs, expose_side j d ht⟩

private theorem other_old (i : Fin n) (d : Fin D) (hne : i ≠ a) :
    Old (d.val+1) (rename (exchange i d) (point D a)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  obtain rfl := mem_singleton.mp hy
  exact exchange_other i d hne

theorem expose_point (i j : Fin n) (d : Fin D) (hne : i ≠ a ∨ j ≠ b) :
    Visible i j (d.val+1) (rename (exchange i d) (point D a))
      (rename (exchange j d) (point D b)) := by
  have hs (k : Fin n) : Side k d.val (point D k) :=
    fun _ hx => Or.inr (mem_singleton.mp hx)
  rcases hne with h|h
  · exact Or.inr ⟨other_old i d h, expose_side j d (hs b)⟩
  · exact Or.inl ⟨expose_side i d (hs a), other_old j d h⟩

end UniversalClique.Grid
