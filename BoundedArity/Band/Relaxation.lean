module

public import BoundedArity.RelaxationCeiling

/-!
# The finite-alphabet version of the information relaxation

The band manuscript tests all homogeneous inequalities valid for finite
alphabets. The earlier project defines validity for countable alphabets with
finite joint entropy. A finite witness for a positive multiple of a grouped
projection checks inequalities from either domain.
-/

@[expose] public section

namespace BoundedArity

/-- Validity for all finite-alphabet joint entropy tables on `k` labels. -/
def ValidFiniteInformation {k : ℕ} (a : Finset (Fin k) → ℝ) : Prop :=
  ∀ h : Finset (Fin k) → ℝ,
    IsFiniteEntropyTable.{0,0} h → 0 ≤ inequalityValue a h

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The same formal table passes all finite-alphabet-valid inequalities at
every arity up to `r`, together with the Shannon and access constraints. -/
def FiniteFeasibleAtArity (r : ℕ) (Γ : AccessStructure P)
    (F : Finset (Option P) → ℝ) : Prop :=
  IsPolymatroid F ∧ HasNormalizedAccess Γ F ∧
    ∀ k : ℕ, k ≤ r →
    ∀ a : Finset (Fin k) → ℝ, ValidFiniteInformation a →
    ∀ A : Fin k → Finset (Option P),
      0 ≤ inequalityValue a (groupProjection F A)

/-- Countable-alphabet validity implies validity on each finite law. -/
theorem FiniteFeasibleAtArity.toFeasibleAtArity {r : ℕ} {Γ : AccessStructure P}
    {F : Finset (Option P) → ℝ} (hF : FiniteFeasibleAtArity r Γ F) :
    FeasibleAtArity r Γ F := by
  refine ⟨hF.1, hF.2.1, ?_⟩
  intro k hk a ha A
  exact hF.2.2 k hk a (fun _ hh => ha.apply_finite hh) A

/-- The scale and the finite joint law can each depend on the grouping. -/
theorem finiteFeasibleAtArity_of_scaled_local_entropy {r : ℕ} {Γ : AccessStructure P}
    {F : Finset (Option P) → ℝ} (hpoly : IsPolymatroid F)
    (haccess : HasNormalizedAccess Γ F)
    (hlocal : ∀ (k : ℕ), k ≤ r → ∀ A : Fin k → Finset (Option P),
      ∃ c : ℝ, 0 < c ∧
        IsFiniteEntropyTable.{0,0} (fun I => c * groupProjection F A I)) :
    FiniteFeasibleAtArity r Γ F := by
  refine ⟨hpoly, haccess, ?_⟩
  intro k hk a ha A
  obtain ⟨c, hc, htable⟩ := hlocal k hk A
  exact inequalityValue_nonneg_of_scaled a (groupProjection F A) c hc (ha _ htable)

/-- Values attained by the maximum physical singleton on finite-alphabet feasibility. -/
def FiniteFeasibleShareValues (r : ℕ) (Γ : AccessStructure P) : Set ℝ :=
  {L | ∃ F : Finset (Option P) → ℝ, FiniteFeasibleAtArity r Γ F ∧ maxShare F = L}

/-- The infimum in the finite-alphabet formulation of the band manuscript. -/
noncomputable def finiteRelaxationValue (r : ℕ) (Γ : AccessStructure P) : ℝ :=
  sInf (FiniteFeasibleShareValues r Γ)

theorem finiteFeasibleShareValues_bddBelow (r : ℕ) (Γ : AccessStructure P) :
    BddBelow (FiniteFeasibleShareValues r Γ) := by
  let : Nonempty P := Γ.nonempty_participants
  refine ⟨0, ?_⟩
  rintro L ⟨F, hF, rfl⟩
  exact hF.1.maxShare_nonneg

/-- Any finite-alphabet-feasible table bounds the infimum by its objective. -/
theorem FiniteFeasibleAtArity.finiteRelaxationValue_le {r : ℕ} {Γ : AccessStructure P}
    {F : Finset (Option P) → ℝ} (hF : FiniteFeasibleAtArity r Γ F) :
    finiteRelaxationValue r Γ ≤ maxShare F := by
  apply csInf_le (finiteFeasibleShareValues_bddBelow r Γ)
  exact ⟨F, hF, rfl⟩

/-- Every finite-alphabet-feasible objective is feasible for the older
relaxation. Nonemptiness ensures that the real infimum comparison applies. -/
theorem relaxationValue_le_finiteRelaxationValue {r : ℕ} {Γ : AccessStructure P}
    (hne : (FiniteFeasibleShareValues r Γ).Nonempty) :
    relaxationValue r Γ ≤ finiteRelaxationValue r Γ := by
  apply csInf_le_csInf (feasibleShareValues_bddBelow Γ r) hne
  rintro L ⟨F, hF, hL⟩
  exact ⟨F, hF.toFeasibleAtArity, hL⟩

end BoundedArity
