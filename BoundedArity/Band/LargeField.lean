module

public import BoundedArity.Band.ObservedBlocks
public import BoundedArity.Band.BlockTotals

/-! # The grouped local model over every sufficiently large field -/

@[expose] public section
namespace BoundedArity.Band

variable {P G : Type*} [Fintype P] [DecidableEq P] [Fintype G]
variable {K : Type*} [Field K] {Γ : AccessStructure P} {r lo hi : ℕ}

/-- Proposition 4.3. One common system of participant subspaces and one
nonzero secret vector realize the global profile on every union of the given
groups, including privacy and reconstruction at every observed coalition. -/
theorem localModel_largeField (groups : G → Finset P) (hband : OnBand Γ lo hi)
    (hg : Fintype.card G ≤ r) (hK : (unionBudget r : ℕ∞) < ENat.card K) :
    LocalModel K Γ r lo hi groups := by
  classical
  let A := observedMiddleAllocation groups r lo hi hg
  obtain ⟨x, z, hz, hs, hl, ho, hm⟩ :=
    exists_grouped_blocks (K := K) (Γ := Γ) groups A hband.lower_pos hg hK
  exact localModel_of_labelled_blocks groups A hband x z hz hs hl ho hm

end BoundedArity.Band
