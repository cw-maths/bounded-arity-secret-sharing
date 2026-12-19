module

public import BoundedArity.Band.Profile

/-! # The four-participant example

The paper's labels 1, 2, 3, 4 are represented by 0, 1, 2, 3 in `Fin 4`.
The secret has index `none`.
-/

@[expose] public section

namespace BoundedArity.Band.WorkedExample

def access : AccessStructure (Fin 4) where
  Authorized U := {0, 1, 2} ⊆ U ∨ {2, 3} ⊆ U
  upward_closed := fun hUV h => h.elim
    (fun h₁ => Or.inl (h₁.trans hUV)) (fun h₂ => Or.inr (h₂.trans hUV))
  empty_unauthorized := by decide
  univ_authorized := by decide

private instance (U : Finset (Fin 4)) : Decidable (access.Authorized U) :=
  inferInstanceAs (Decidable ({0, 1, 2} ⊆ U ∨ {2, 3} ⊆ U))

theorem onBand : OnBand access 2 3 := by
  constructor <;> decide

/-- The entries for group 2, groups 1 and 2, and groups 2 and 3, respectively. -/
theorem grouped_values :
    table access 3 2 3 {some 2, none} = 74 ∧
    table access 3 2 3 {some 0, some 1, some 2, none} = 145 ∧
    table access 3 2 3 {some 2, some 3, none} = 137 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold table unauthorizedBit <;> split_ifs with h h'
  all_goals first | decide | exact absurd h (by decide) | exact absurd h' (by decide)

theorem arity_three_constants : ceiling 3 2 = 649 ∧ ceiling 3 3 = 5833 := by decide

end BoundedArity.Band.WorkedExample
