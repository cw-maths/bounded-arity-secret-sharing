module

public import BoundedArity.Interpolation
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The uniform population of labeled proper access structures

A point of the population is the set of all its authorized coalitions on
`Fin n`. Thus two points agree exactly when all coalitions have the same
authorization status. Labels are retained. The counting fractions below
give every point the same weight whenever the population is nonempty.
-/

@[expose] public section

namespace BoundedArity.Band

/-- The finite population on the participant labels `Fin n`. -/
abbrev LabeledPopulation (n : ℕ) :=
  {F : Finset (Finset (Fin n)) //
    ∅ ∉ F ∧ Finset.univ ∈ F ∧
      ∀ ⦃U V : Finset (Fin n)⦄, U ⊆ V → U ∈ F → V ∈ F}

def toAccessStructure {n : ℕ} (F : LabeledPopulation n) :
    AccessStructure (Fin n) where
  Authorized U := U ∈ F.val
  empty_unauthorized := F.property.1
  univ_authorized := F.property.2.1
  upward_closed := fun hUV hU => F.property.2.2 hUV hU

noncomputable def ofAccessStructure {n : ℕ} (Γ : AccessStructure (Fin n)) :
    LabeledPopulation n := by
  classical
  refine ⟨Finset.univ.filter Γ.Authorized, ?_, ?_, ?_⟩
  · simp [Γ.empty_unauthorized]
  · simp [Γ.univ_authorized]
  · intro U V hUV hU
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Γ.upward_closed hUV (Finset.mem_filter.mp hU).2⟩

@[simp] theorem mem_ofAccessStructure {n : ℕ} (Γ : AccessStructure (Fin n))
    (U : Finset (Fin n)) : U ∈ (ofAccessStructure Γ).val ↔ Γ.Authorized U := by
  classical
  simp [ofAccessStructure]

@[simp] theorem ofAccessStructure_toAccessStructure {n : ℕ} (F : LabeledPopulation n) :
    ofAccessStructure (toAccessStructure F) = F := by
  apply Subtype.ext
  apply Finset.ext
  intro U
  exact mem_ofAccessStructure (toAccessStructure F) U

private theorem eq_of_authorized_eq {n : ℕ} {Γ Δ : AccessStructure (Fin n)}
    (h : Γ.Authorized = Δ.Authorized) : Γ = Δ := by
  cases Γ
  cases Δ
  cases h
  rfl

@[simp] theorem toAccessStructure_ofAccessStructure {n : ℕ} (Γ : AccessStructure (Fin n)) :
    toAccessStructure (ofAccessStructure Γ) = Γ :=
  eq_of_authorized_eq (funext fun U => propext (mem_ofAccessStructure Γ U))

/-- A labeled coalition family gives exactly one access structure and vice versa. -/
noncomputable def populationEquiv (n : ℕ) :
    LabeledPopulation n ≃ AccessStructure (Fin n) where
  toFun := toAccessStructure
  invFun := ofAccessStructure
  left_inv := ofAccessStructure_toAccessStructure
  right_inv := toAccessStructure_ofAccessStructure

/-- Choosing one label and authorizing precisely coalitions containing it
shows the population really is nonempty for every positive size. -/
theorem population_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (LabeledPopulation n) := by
  let p : Fin n := ⟨0, hn⟩
  refine ⟨ofAccessStructure {
    Authorized := fun U => p ∈ U
    upward_closed := fun hUV hU => hUV hU
    empty_unauthorized := Finset.notMem_empty p
    univ_authorized := Finset.mem_univ p }⟩

theorem populationCard_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.card (LabeledPopulation n) :=
  Nat.card_pos_iff.mpr ⟨population_nonempty hn, inferInstance⟩

/-- Uniform counting fraction for a property of labeled proper access
structures. At `n = 0` the population is empty and Lean's division gives zero. -/
noncomputable def populationFraction (n : ℕ) (Q : AccessStructure (Fin n) → Prop) : ℝ :=
  (Nat.card {F : LabeledPopulation n // Q (toAccessStructure F)} : ℝ) /
    (Nat.card (LabeledPopulation n) : ℝ)

theorem populationFraction_mono {n : ℕ} {Q R : AccessStructure (Fin n) → Prop}
    (h : ∀ Γ, Q Γ → R Γ) : populationFraction n Q ≤ populationFraction n R := by
  unfold populationFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Nat.card_le_card_of_injective
    (fun F : {F : LabeledPopulation n // Q (toAccessStructure F)} =>
      (⟨F.val, h _ F.property⟩ : {F : LabeledPopulation n // R (toAccessStructure F)}))
  exact fun _ _ heq => Subtype.ext (congrArg
    (fun F : {F : LabeledPopulation n // R (toAccessStructure F)} => F.val) heq)

theorem populationFraction_le_one {n : ℕ} (Q : AccessStructure (Fin n) → Prop) :
    populationFraction n Q ≤ 1 := by
  unfold populationFraction
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end BoundedArity.Band
