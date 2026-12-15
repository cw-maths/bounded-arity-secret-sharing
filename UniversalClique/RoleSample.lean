module

public import UniversalClique.TagScores
public import UniversalClique.KeyProduct
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin

/-!
# Sampling distinct key positions for ordinary and synthetic roles

Use a uniform injection as a public tag. A role permutation only
reindexes this tag, leaving the key tuple untouched. The sampled
observations therefore have the required symmetry for any two laws
on the underlying keys and public information.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset

abbrev Sample (n D k : ℕ) := Role n D ↪ Fin k

variable {n D k : ℕ} {W X : Type}

def sampled (S : Finset (Role n D)) :
    Sample n D k × (W × (Fin k → X)) → Sample n D k × (W × (Fin k → Option X)) :=
  tagView (fun e => observe (S.map e))

theorem sample_nonempty (h : Fintype.card (Role n D) ≤ k) : Nonempty (Sample n D k) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

theorem sampled_mono (S T : Finset (Role n D)) (h : S ⊆ T) :
    Reads (sampled (k := k) (W := W) (X := X) T) (sampled S) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ he
  simp only [sampled, tagView, Prod.mk.injEq] at he ⊢
  obtain ⟨rfl,hxy⟩ := he
  exact ⟨rfl, observe_mono (map_subset_map.mpr h) _ _ hxy⟩

theorem sampled_symm (p q : W × (Fin k → X) → ℝ) :
    Symmetric (tagged p) (tagged q) (sampled (n := n) (D := D)) := by
  intro π
  let τ : Equiv.Perm (Sample n D k) := Equiv.embeddingCongr π.symm (Equiv.refl _)
  refine ⟨Equiv.prodCongr τ (Equiv.refl _), fun _ => rfl, fun _ => rfl, ?_⟩
  rintro S ⟨e,x⟩ ⟨f,y⟩
  change (τ e, observe (S.map (τ e)) x) = (τ f, observe (S.map (τ f)) y) ↔
    (e, observe ((S.map π.toEmbedding).map e) x) =
      (f, observe ((S.map π.toEmbedding).map f) y)
  simp only [Prod.mk.injEq, τ.apply_eq_iff_eq, map_map]
  rfl

end UniversalClique.FiniteScore
