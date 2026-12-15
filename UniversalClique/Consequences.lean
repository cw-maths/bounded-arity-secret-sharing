module

public import UniversalClique.ConditionalTable
public import UniversalClique.Setup

/-!
# The precise open statements and the end of the argument

There are two explicit inputs to the conditional result. Neither is proved
in this checkpoint. No declaration below postulates either input as an axiom.
The scheme, family, objective and quantifier order have separate definitions.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity

open scoped ENNReal

/-- OPEN. The physical reduction must produce a *single* setup implementing
all clique tests, with both entropy profiles for this same setup, from
a low-cost deal with finite underlying entropy. The theorem below
applies this hypothesis to a canonical deal, so discarded randomness
places no restriction on the final claim. The constants are in bits. -/
def PhysicalToProfiles : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ c : ℕ, ∀ d : Deal (Participant k),
    pmfEntropy d.μ ≠ ⊤ → d.Perfect (authorized (canonicalCodec k)) →
    d.total ≤ ↑(c * blockSize k ^ 2) →
    ∃ u : Setup k, u.Implements ∧ Nonempty (u.Profiles c)

/-- OPEN GOAL. Total physical share entropy grows faster than n².
Equivalently the average share entropy grows faster than n. -/
def AverageGoal : Prop :=
  ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
    d.Perfect (family n) → ↑(c * n ^ 2) < d.total

/-- OPEN GOAL. One real physical share must exceed cn bits.
The participant witnessing this may depend on the scheme. -/
def MaximumGoal : Prop :=
  ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : Deal (People n),
    d.Perfect (family n) → ∃ i : People n, ↑(c * n) < d.cost i

/-- On unpadded blocks, a physical bound c converts into a key price
of 900c through the two random-prefix inequalities. -/
theorem blocks_of_profiles_and_obstruction
    (physical : PhysicalToProfiles) (obstruction : CliqueObstruction) (c : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : Deal (Participant k),
      d.Perfect (authorized (canonicalCodec k)) → ↑(c * blockSize k ^ 2) < d.total := by
  obtain ⟨a, ha⟩ := physical
  obtain ⟨b, hb⟩ := obstruction (900 * c) (by positivity)
  refine ⟨max (max a b) 2, ?_⟩
  intro k hk d perfect
  by_contra! low
  have hfin := d.canonical_finite (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) low)
  obtain ⟨u, hi, ⟨p⟩⟩ := ha k (by omega) c d.canonical hfin
    (d.canonical_perfect perfect) (by rw [d.canonical_total]; exact low)
  exact hb k (by omega) u hi (u.within_of_profiles (by omega) (by positivity) p)

/-- Uniformly for all sufficiently large n. The same padded family works
for every constant c. Both unsolved hypotheses remain in the signature. -/
theorem average_of_profiles_and_obstruction
    (physical : PhysicalToProfiles) (obstruction : CliqueObstruction) : AverageGoal := by
  intro c
  obtain ⟨a, ha⟩ := blocks_of_profiles_and_obstruction physical obstruction (c * 6144 ^ 2)
  refine ⟨blockSize (max a 2), ?_⟩
  intro n hn d hd
  have hk : max a 2 ≤ blockIndex n := index_large hn
  have hratio : n ≤ 6144 * blockSize (blockIndex n) :=
    (next_too_large n).le.trans (bounded_ratio (by omega))
  have htotal := ha (blockIndex n) (by omega) (restrictDeal d) (perfect_restrict hd)
  have hc : c * n ^ 2 ≤ c * 6144 ^ 2 * blockSize (blockIndex n) ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hratio 2)
  exact lt_of_le_of_lt (Nat.cast_le.mpr hc) (htotal.trans_le (total_restrict d))

/-- This implication is unconditional. -/
theorem maximum_of_average (average : AverageGoal) : MaximumGoal := by
  intro c
  obtain ⟨n₀, hn⟩ := average c
  refine ⟨n₀, ?_⟩
  intro n h d hd
  have hh := hn n h d hd
  have result := d.large_share c (by rw [card_people]; exact hh)
  rwa [card_people] at result

/-- Conditional conclusion for the requested single share. -/
theorem maximum_of_profiles_and_obstruction
    (physical : PhysicalToProfiles) (obstruction : CliqueObstruction) : MaximumGoal :=
  maximum_of_average (average_of_profiles_and_obstruction physical obstruction)

end UniversalClique
