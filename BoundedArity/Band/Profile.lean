module

public import BoundedArity.FormalTable

/-! The global witness from Theorem 1.2. All its entries are defined before
the grouping or the field is chosen. -/

@[expose] public section

namespace BoundedArity.Band

def unionBudget (r : ℕ) : ℕ := 2 ^ r

def codimension (r hi j : ℕ) : ℕ := (unionBudget r + 1) ^ (hi - j)

def ceiling (r width : ℕ) : ℕ :=
  1 + unionBudget r * (unionBudget r + 1) ^ width

def profile (r lo hi j : ℕ) : ℕ :=
  let B := ceiling r (hi - lo)
  if j < lo then B * j
  else if j ≤ hi then B * lo - codimension r hi j
  else B * lo

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Every size in the closed interval is unrestricted apart from monotonicity. -/
structure OnBand (Γ : AccessStructure P) (lo hi : ℕ) : Prop where
  lower_pos : 1 ≤ lo
  ordered : lo ≤ hi
  upper_le : hi ≤ Fintype.card P
  small_private : ∀ U : Finset P, U.card < lo → ¬ Γ.Authorized U
  large_authorized : ∀ U : Finset P, hi < U.card → Γ.Authorized U

noncomputable def table (Γ : AccessStructure P) (r lo hi : ℕ)
    (X : Finset (Option P)) : ℕ :=
  profile r lo hi (physicalPart X).card +
    if none ∈ X then unauthorizedBit Γ (physicalPart X) else 0

noncomputable def realTable (Γ : AccessStructure P) (r lo hi : ℕ)
    (X : Finset (Option P)) : ℝ :=
  (table Γ r lo hi X : ℝ)

/-- The middle branch subtracts a genuine codimension even with Nat subtraction. -/
theorem codimension_le_capacity (r lo hi j : ℕ) (hlo : 1 ≤ lo) (hj : lo ≤ j) :
    codimension r hi j ≤ ceiling r (hi - lo) * lo := by
  have hpow : codimension r hi j ≤ (unionBudget r + 1) ^ (hi - lo) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hm : 1 ≤ unionBudget r := by change 0 < 2 ^ r; positivity
  have hscale := Nat.mul_le_mul_right ((unionBudget r + 1) ^ (hi - lo)) hm
  have hlast := Nat.mul_le_mul_left (ceiling r (hi - lo)) hlo
  simp only [Nat.one_mul, Nat.mul_one] at hscale hlast
  exact le_trans hpow (le_trans (by unfold ceiling; omega) hlast)

theorem profile_singleton_le (r lo hi : ℕ) (hlo : 1 ≤ lo) :
    profile r lo hi 1 ≤ ceiling r (hi - lo) := by
  by_cases h : 1 < lo
  · simp [profile, h]
  · have heq : lo = 1 := by omega
    subst lo
    simp only [profile, lt_self_iff_false, ite_false, Nat.mul_one]
    split_ifs <;> omega

theorem table_empty (Γ : AccessStructure P) (r lo hi : ℕ) (hlo : 1 ≤ lo) :
    table Γ r lo hi ∅ = 0 := by
  have h : 0 < lo := by omega
  simp [table, profile, h]

theorem table_singleton_le (Γ : AccessStructure P) (r lo hi : ℕ)
    (hlo : 1 ≤ lo) (p : P) :
    table Γ r lo hi {some p} ≤ ceiling r (hi - lo) := by
  simpa [table] using profile_singleton_le r lo hi hlo

theorem table_normalizedAccess (Γ : AccessStructure P) (r lo hi : ℕ)
    (hlo : 1 ≤ lo) : HasNormalizedAccess Γ (realTable Γ r lo hi) := by
  have h : 0 < lo := by omega
  constructor
  · simp [realTable, table, profile, h]
  · intro U
    simp [realTable, table]

end BoundedArity.Band
