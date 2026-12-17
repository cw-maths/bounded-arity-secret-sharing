module

public import UniversalClique.DealerEntropy
public import UniversalClique.LowerBound

/-!
# Superquadratic joint share entropy and dealer randomness
-/

@[expose] public section
namespace UniversalClique

open BoundedArity
open scoped ENNReal

/-- The joint tuple of shares alone, excluding the secret and all unused coins. -/
theorem jointLowerBound (c : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : Deal (JointPeople N),
      d.Perfect (jointFamily N) → ↑(c * N ^ 2) < d.joint :=
  joint_of_average averageLowerBound c

/-- Every discrete input generating the shares with the secret has superquadratic
entropy, even if that input may depend on the secret. -/
theorem dealerLowerBound (c : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : Deal (JointPeople N),
      d.Perfect (jointFamily N) → ∀ {R : Type} (coins : d.Ω → R),
        d.Generates coins → ↑(c * N ^ 2) < pmfEntropy (d.μ.map coins) := by
  obtain ⟨m,hm⟩ := jointLowerBound (c+1)
  refine ⟨m+1, ?_⟩
  intro N hn d hd R coins h
  have hN : 0 < N := by omega
  have hb : 1 + c * N ^ 2 ≤ (c+1) * N ^ 2 := by
    rw [add_mul, one_mul, add_comm]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
  by_contra! low
  apply (not_le_of_gt (hm N (by omega) d hd))
  refine (d.joint_le_coins coins h).trans ((add_le_add le_rfl low).trans ?_)
  simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ≥0∞)).mpr hb

end UniversalClique
