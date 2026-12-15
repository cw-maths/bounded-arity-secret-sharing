module

public import UniversalClique.FinitePrediction

/-!
# Finite observations of a clipped score

Rounding a normalized clipped likelihood down to a multiple of δ
gives a fixed finite alphabet, independent of the underlying array.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

theorem choose_rounding (K δ : ℝ) (hK : 1 < K) (hδ : 0 < δ) :
    ∃ (L : Finset ℝ) (r : ℝ → ℝ), ∀ a, 0 ≤ a →
      r a ∈ L ∧ 0 ≤ r a ∧ r a ≤ 1 ∧ |min 1 (a / K) - r a| ≤ δ := by
  classical
  let grid (n : ℕ) := (n : ℝ) * δ
  refine ⟨(Finset.range (⌊1 / δ⌋₊ + 1)).image grid,
    fun a => grid ⌊min 1 (a / K) / δ⌋₊, ?_⟩
  intro a ha
  let x := min 1 (a / K)
  have hx : 0 ≤ x := le_min zero_le_one (div_nonneg ha (zero_lt_one.trans hK).le)
  have hx' : x ≤ 1 := min_le_left _ _
  have hle : grid ⌊x / δ⌋₊ ≤ x :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hx hδ.le))
  refine ⟨Finset.mem_image.mpr ⟨⌊x / δ⌋₊, Finset.mem_range.mpr ?_, rfl⟩,
    mul_nonneg (Nat.cast_nonneg _) hδ.le, hle.trans hx', ?_⟩
  · exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hx' hδ.le))
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add']
    have ht := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (x / δ))
    simpa only [grid, add_mul, one_mul] using ht.le

end UniversalClique.FiniteScore
