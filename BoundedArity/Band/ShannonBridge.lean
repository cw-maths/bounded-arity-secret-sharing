module

public import BoundedArity.GroupModel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recovering the Shannon constraints from tests of three groups

A representation and its positive scale may vary with the test. Three specified
labels encode a pair of coalitions and their intersection. Rank submodularity
then gives the whole-table Shannon inequality for that pair.
-/

@[expose] public section

namespace BoundedArity

section Rank

variable {K G V : Type*} [Field K] [DecidableEq G] [AddCommGroup V] [Module K V]

omit [DecidableEq G] in
private theorem jointSubspace_mono_of_subset (W : G → Submodule K V)
    {I J : Finset G} (h : I ⊆ J) : jointSubspace W I ≤ jointSubspace W J := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact le_jointSubspace W J (h hi)

private theorem jointSubspace_union_eq (W : G → Submodule K V) (I J : Finset G) :
    jointSubspace W (I ∪ J) = jointSubspace W I ⊔ jointSubspace W J := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rcases Finset.mem_union.mp hi with h | h
    · exact (le_jointSubspace W I h).trans le_sup_left
    · exact (le_jointSubspace W J h).trans le_sup_right
  · exact sup_le (jointSubspace_mono_of_subset W (Finset.subset_union_left))
      (jointSubspace_mono_of_subset W (Finset.subset_union_right))

/-- Natural rank tables are normalized, monotone and submodular. -/
theorem LinearRankRealizes.rank_laws {g : Finset G → ℕ} (h : LinearRankRealizes K g) :
    g ∅ = 0 ∧ (∀ I J, I ⊆ J → g I ≤ g J) ∧
      (∀ I J, g (I ∪ J) + g (I ∩ J) ≤ g I + g J) := by
  classical
  obtain ⟨n, W, hr⟩ := h
  have ranks (I : Finset G) : g I = Module.finrank K (jointSubspace W I) := hr I
  refine ⟨by simp [ranks], ?_, ?_⟩
  · intro I J hIJ
    rw [ranks I, ranks J]
    exact Submodule.finrank_mono (jointSubspace_mono_of_subset W hIJ)
  · intro I J
    have hcap : jointSubspace W (I ∩ J) ≤ jointSubspace W I ⊓ jointSubspace W J :=
      le_inf (jointSubspace_mono_of_subset W Finset.inter_subset_left)
        (jointSubspace_mono_of_subset W Finset.inter_subset_right)
    rw [ranks (I ∪ J), ranks (I ∩ J), ranks I, ranks J, jointSubspace_union_eq]
    exact (Nat.add_le_add_left (Submodule.finrank_mono hcap) _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq _ _)

end Rank

/-- A real table whose every three-group projection is a positive rescaling
of a rank table satisfies all whole-table Shannon constraints. -/
theorem isPolymatroid_of_three_group_ranks {P K : Type*} [DecidableEq P] [Field K]
    (F : Finset (Option P) → ℝ)
    (hlocal : ∀ A : Fin 3 → Finset (Option P),
      ∃ (c : ℝ) (g : Finset (Fin 3) → ℕ), 0 < c ∧ LinearRankRealizes K g ∧
        ∀ I, (g I : ℝ) = c * groupProjection F A I) : IsPolymatroid F := by
  classical
  have pair (X Y : Finset (Option P)) :
      F ∅ = 0 ∧ F (X ∩ Y) ≤ F Y ∧ F (X ∪ Y) + F (X ∩ Y) ≤ F X + F Y := by
    let A : Fin 3 → Finset (Option P) := ![X, Y, X ∩ Y]
    let I : Finset (Fin 3) := {0, 2}
    let J : Finset (Fin 3) := {1, 2}
    have gi : I.biUnion A = X := by ext p; simp [I, A]
    have gj : J.biUnion A = Y := by ext p; simp [J, A]
    have gij : (I ∪ J).biUnion A = X ∪ Y := by
      rw [Finset.union_biUnion, gi, gj]
    have common : I ∩ J = {2} := by decide
    have cap : (I ∩ J).biUnion A = X ∩ Y := by simp [common, A]
    obtain ⟨c, g, hc, hg, hscale⟩ := hlocal A
    obtain ⟨h0, hmono, hsub⟩ := hg.rank_laws
    have szero := hscale ∅
    rw [h0, Nat.cast_zero] at szero
    simp only [groupProjection, Finset.biUnion_empty] at szero
    have hm : (g (I ∩ J) : ℝ) ≤ g J := by
      exact_mod_cast hmono (I ∩ J) J Finset.inter_subset_right
    have hs : (g (I ∪ J) : ℝ) + g (I ∩ J) ≤ g I + (g J : ℝ) := by
      exact_mod_cast hsub I J
    simp only [hscale, groupProjection, gi, gj, gij, cap] at hm hs
    exact ⟨(mul_eq_zero.mp szero.symm).resolve_left hc.ne',
      (le_of_mul_le_mul_left hm hc),
      le_of_mul_le_mul_left (by simpa only [mul_add] using hs) hc⟩
  refine ⟨(pair ∅ ∅).1, ?_, fun X Y => (pair X Y).2.2⟩
  intro X Y hXY
  simpa only [Finset.inter_eq_left.mpr hXY] using (pair X Y).2.1

end BoundedArity
