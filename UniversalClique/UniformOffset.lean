module

public import UniversalClique.UniformPrefix
public import UniversalClique.PhysicalBudget

/-!
# The public law of physical positions

A uniform pair of an offset vector and a group number gives exactly the
double average used by the physical budget.
-/

@[expose] public section

namespace UniversalClique.PhysicalBudget

/-- Independent uniform choices of the offset vector and the group number. -/
noncomputable def positions (k : ℕ) : PMF ((Row k → Offset k) × Offset k) :=
  let _ : Nonempty (Offset k) := ⟨⟨0, width_positive k⟩⟩
  BoundedArity.uniformPMF _

theorem positions_mean {k : ℕ} (f : ((Row k → Offset k) × Offset k) → ℝ) :
    (∑ x, (positions k x).toReal * f x) =
      (∑ s : Row k → Offset k, ∑ j : Offset k, f (s, j)) /
        ((Fintype.card (Row k → Offset k) : ℝ) * width k) := by
  let _ : Nonempty (Offset k) := ⟨⟨0, width_positive k⟩⟩
  unfold positions
  rw [UniformPrefix.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Fintype.card_fin]

end UniversalClique.PhysicalBudget
