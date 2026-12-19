module

public import BoundedArity.Band.TypicalReduction

/-!
# From monotone Boolean functions to proper access structures

The slice formulation in Beimel–Farràs, Definition 3.1 and Theorem 3.2,
can be read with all labelled monotone families in the denominator.
This file proves the transfer to the proper population used here.
The concentration of the monotone families is an external hypothesis.
-/

@[expose] public section

namespace BoundedArity.Band

open Filter
open scoped Topology

/-- Truth sets of all monotone Boolean functions, including the two constants. -/
abbrev MonotoneFamily (n : ℕ) :=
  {F : Finset (Finset (Fin n)) //
    ∀ ⦃U V : Finset (Fin n)⦄, U ⊆ V → U ∈ F → V ∈ F}

/-- Below the lower endpoint every set is out. Above the upper endpoint every
set is in. The upper endpoint is one above the midpoint for even sizes and
two above the rounded-down midpoint for odd sizes. -/
def InMiddleSlice {n : ℕ} (F : MonotoneFamily n) : Prop :=
  (∀ U : Finset (Fin n), U.card < n / 2 - 1 → U ∉ F.val) ∧
  (∀ U : Finset (Fin n), n / 2 + 1 + n % 2 < U.card → U ∈ F.val)

noncomputable def sliceFraction (n : ℕ) : ℝ :=
  (Nat.card {F : MonotoneFamily n // InMiddleSlice F} : ℝ) /
    (Nat.card (MonotoneFamily n) : ℝ)

/-- Once the two endpoints lie strictly between 0 and n, every family in
the slice is already proper. Passing to proper families only decreases
the denominator. This finite comparison needs no enumeration theorem. -/
theorem sliceFraction_le {n : ℕ} (hn : 4 ≤ n) :
    sliceFraction n ≤ populationFraction n (fun Γ =>
      OnBand Γ (typicalLower n) (typicalUpper n)) := by
  have hlo : 1 ≤ typicalLower n := by unfold typicalLower; omega
  have heq : typicalUpper n = n / 2 + 1 + n % 2 := by
    unfold typicalUpper typicalLower typicalWidth
    omega
  have hhi : n / 2 + 1 + n % 2 < n := by omega
  have hden : Nat.card (LabeledPopulation n) ≤ Nat.card (MonotoneFamily n) :=
    Nat.card_le_card_of_injective (fun F => ⟨F.val, F.property.2.2⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun F : MonotoneFamily n => F.val) h))
  let toProper : {F : MonotoneFamily n // InMiddleSlice F} → LabeledPopulation n :=
    fun F => ⟨F.val.val, F.property.1 ∅ (by simp; omega),
      F.property.2 Finset.univ (by simpa using hhi), F.val.property⟩
  have good (F : {F : MonotoneFamily n // InMiddleSlice F}) :
      OnBand (toAccessStructure (toProper F)) (typicalLower n) (typicalUpper n) := by
    rw [heq]
    exact ⟨hlo, by unfold typicalLower; omega, by simpa using hhi.le, F.property.1, F.property.2⟩
  unfold sliceFraction populationFraction
  refine div_le_div₀ (Nat.cast_nonneg _) ?_ (Nat.cast_pos.mpr (populationCard_pos (by omega)))
    (Nat.cast_le.mpr hden)
  · apply Nat.cast_le.mpr
    let family := fun X : {G : LabeledPopulation n //
      OnBand (toAccessStructure G) (typicalLower n) (typicalUpper n)} => X.val.val
    exact Nat.card_le_card_of_injective (fun F => ⟨toProper F, good F⟩)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg family h)))

/-- A counting result for all monotone Boolean functions is sufficient.
No estimate on the growth of the total number of families is needed. -/
theorem korshunovInput_of_slices (h : Tendsto sliceFraction atTop (𝓝 1)) :
    KorshunovInput := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h (tendsto_const_nhds (x := (1 : ℝ)))
  · exact (eventually_ge_atTop 4).mono (fun _ hn => sliceFraction_le hn)
  · exact Eventually.of_forall (fun _ => populationFraction_le_one _)

end BoundedArity.Band
