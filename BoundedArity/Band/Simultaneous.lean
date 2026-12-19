module

public import BoundedArity.Band.Endpoints
public import BoundedArity.Band.Slices

/-!
# A common set of access structures for all arities and fields

The same band event suffices for every arity, although the witness and its
bound depend on the arity. Both the finite and countable formulations are
included. The two limit theorems specify their counting inputs explicitly.
-/

@[expose] public section

namespace BoundedArity.Band

open Filter
open scoped Topology

universe v
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- For each arity, both information relaxations and all their prescribed-field
rank strengthenings satisfy the same numerical bound. -/
def SimultaneousCeilings (Γ : AccessStructure P) (w : ℕ) : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    finiteRelaxationValue r Γ ≤ (ceiling r w : ℝ) ∧
    relaxationValue r Γ ≤ (ceiling r w : ℝ) ∧
    ∀ (K : Type v) [Field K],
      finiteRankRelaxationValue K r Γ ≤ (ceiling r w : ℝ) ∧
      rankRelaxationValue K r Γ ≤ (ceiling r w : ℝ)

theorem band_simultaneous {Γ : AccessStructure P} {lo hi w : ℕ}
    (h : OnBand Γ lo hi) (hw : hi - lo ≤ w) : SimultaneousCeilings.{v} Γ w := by
  intro r hr
  have hb : ceiling r (hi - lo) ≤ ceiling r w :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos (unionBudget r)) hw)) _
  have hreal := (Nat.cast_le (α := ℝ)).mpr hb
  refine ⟨(band_ceiling hr h).trans hreal, (band_countable_ceiling hr h).trans hreal, ?_⟩
  intro K _
  obtain ⟨hf, hc⟩ := band_rank_ceilings K hr h
  exact ⟨hf.trans hreal, hc.trans hreal⟩

private theorem typical_simultaneous {n : ℕ} {Γ : AccessStructure (Fin n)}
    (h : OnBand Γ (typicalLower n) (typicalUpper n)) :
    SimultaneousCeilings.{v} Γ 3 := by
  apply band_simultaneous h
  unfold typicalUpper typicalWidth
  omega

/-- A finite comparison, independent of the asymptotic enumeration theorem. -/
theorem sliceFraction_le_simultaneous {n : ℕ} (hn : 4 ≤ n) :
    sliceFraction n ≤ populationFraction n (fun Γ => SimultaneousCeilings.{v} Γ 3) :=
  (sliceFraction_le hn).trans (populationFraction_mono (fun _ h => typical_simultaneous h))

/-- The arity and field quantifiers are inside the event of limiting fraction one. -/
theorem almost_all_simultaneous (hK : KorshunovInput) :
    Tendsto (fun n => populationFraction n (fun Γ => SimultaneousCeilings.{v} Γ 3))
      atTop (𝓝 1) :=
  populationFraction_tendsto_one_of_implication hK (fun _ _ h => typical_simultaneous h)

/-- One can equivalently start the deduction from the concentration theorem
phrased for all monotone Boolean functions, including the two constants. -/
theorem almost_all_simultaneous_of_slices (h : Tendsto sliceFraction atTop (𝓝 1)) :
    Tendsto (fun n => populationFraction n (fun Γ => SimultaneousCeilings.{v} Γ 3))
      atTop (𝓝 1) :=
  almost_all_simultaneous (korshunovInput_of_slices h)

end BoundedArity.Band
