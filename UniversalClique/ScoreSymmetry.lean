module

public import UniversalClique.ScoreRoles
public import UniversalClique.FiniteScore
public import Mathlib.Logic.Equiv.Fintype

/-!
# Relabeling ordinary roles

A permutation taking one ordinary block to a block of the same size
extends to all roles by fixing the synthetic layers. In particular
every score visible in the original block becomes a score visible at
the same depth in the new block.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

theorem relabel {n D : ℕ} {U B : Finset (Fin n)} (h : U.card = B.card) :
    ∃ π : Equiv.Perm (Role n D), (native D U).map π.toEmbedding = native D B ∧
      ∀ d S, Visible U d S → Visible B d (S.map π.toEmbedding) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq U B h
  let π : Equiv.Perm (Role n D) := Equiv.sumCongr σ (Equiv.refl _)
  refine ⟨π, ?_, ?_⟩
  · rw [← hσ, native, native, map_map, map_map]
    rfl
  intro d S hv
  have hs : ordinary (S.map π.toEmbedding) = (ordinary S).map σ.toEmbedding := by
    ext i
    simp only [mem_ordinary, mem_map_equiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, ← hσ]
    exact map_subset_map.mpr hv.1
  · rw [hs, card_map]
    exact hv.2.1
  · intro r i hi
    rw [mem_map_equiv] at hi
    exact hv.2.2 r i hi

end UniversalClique.FiniteScore
