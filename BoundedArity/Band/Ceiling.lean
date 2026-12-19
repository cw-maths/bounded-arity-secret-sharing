module

public import BoundedArity.Band.LocalModel
public import BoundedArity.Band.Relaxation
public import BoundedArity.Band.ShannonBridge
public import BoundedArity.Band.FieldTransfer
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# The bounded-width ceiling from the grouped linear construction

All tests use the table `realTable Γ r lo hi`. The physical linear model
may depend on the field and the grouping. For information inequalities one
large finite prime field suffices. For prescribed-field rank inequalities a
small finite base field uses scalar restriction from a sufficiently large
extension.
-/

@[expose] public section

namespace BoundedArity.Band

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Local realizations for every physical grouping at every arity up to `r`. -/
def ModelsOver (E : Type*) [Field E] (Γ : AccessStructure P) (r lo hi : ℕ) : Prop :=
  ∀ (k : ℕ), k ≤ r → ∀ groups : Fin k → Finset P, LocalModel E Γ r lo hi groups

/-- Sufficiently large finite fields of small universe suffice for information
validity, and supply the extension-field models for restriction of scalars. -/
def LargeFiniteModels (Γ : AccessStructure P) (r lo hi : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Finite E], (unionBudget r : ℕ∞) < ENat.card E →
    ModelsOver E Γ r lo hi

variable {Γ : AccessStructure P} {r lo hi : ℕ}

/-- Finite-alphabet information inequalities, including the full Shannon
constraints, hold on the same table for all groupings. -/
theorem finiteFeasible_of_large_models (hr : 3 ≤ r) (hlo : 1 ≤ lo)
    (hlarge : LargeFiniteModels Γ r lo hi) :
    FiniteFeasibleAtArity r Γ (realTable Γ r lo hi) := by
  obtain ⟨p, hsize, hp⟩ := Nat.exists_infinite_primes (unionBudget r + 1)
  let : Fact p.Prime := ⟨hp⟩
  have hcard : (unionBudget r : ℕ∞) < ENat.card (ZMod p) := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]
    exact_mod_cast (show unionBudget r < p from hsize)
  have hmodel := hlarge (ZMod p) hcard
  have rankModel (k : ℕ) (hk : k ≤ r) (A : Fin k → Finset (Option P)) :
      LinearRankRealizes (ZMod p) (groupProjection (table Γ r lo hi) A) :=
    LocalModel.groupedRanks A (hmodel k hk _)
  apply finiteFeasibleAtArity_of_scaled_local_entropy
  · apply isPolymatroid_of_three_group_ranks (K := ZMod p)
    intro A
    exact ⟨1, groupProjection (table Γ r lo hi) A, zero_lt_one, rankModel 3 hr A,
      fun I => (one_mul (groupProjection (realTable Γ r lo hi) A I)).symm⟩
  · exact table_normalizedAccess Γ r lo hi hlo
  · intro k hk A
    let c := Real.log (Fintype.card (ZMod p)) / Real.log 2
    refine ⟨c, finiteField_entropyScale_pos (ZMod p), ?_⟩
    have he := rank_entropy_checkpoint (ZMod p) _ (rankModel k hk A)
    simpa only [realTable, groupProjection, c, mul_comm] using he

/-- Every homogeneous linear-rank inequality valid over `K` holds on the
same table, including when `K` is smaller than the union budget. -/
theorem rankConstraints_of_large_models (K : Type*) [Field K]
    (hlarge : LargeFiniteModels Γ r lo hi)
    (hK : (unionBudget r : ℕ∞) < ENat.card K → ModelsOver K Γ r lo hi) :
    RankConstraintsAtArity K r (realTable Γ r lo hi) := by
  classical
  intro k hk a ha A
  let g := groupProjection (table Γ r lo hi) A
  change 0 ≤ inequalityValue a (fun I => (g I : ℝ))
  cases finite_or_infinite K with
  | inl hfin =>
    let : Finite K := hfin
    have hs := linearRankRealizes_mul_of_large_finite_fields (K := K) (unionBudget r) g
      (fun L _ _ hcard => LocalModel.groupedRanks A (hlarge L hcard k hk _))
    have hvalid := ha _ hs
    rw [inequalityValue_nat_mul] at hvalid
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < (unionBudget r + 1 : ℕ))).mp hvalid
  | inr hinf =>
    let : Infinite K := hinf
    have hcard : (unionBudget r : ℕ∞) < ENat.card K := by simp
    exact ha g (LocalModel.groupedRanks A (hK hcard k hk _))

/-- The physical singleton objective of the explicit table. -/
theorem realTable_maxShare_le (Γ : AccessStructure P) (r lo hi : ℕ) (hlo : 1 ≤ lo) :
    maxShare (realTable Γ r lo hi) ≤ (ceiling r (hi - lo) : ℝ) := by
  let : Nonempty P := Γ.nonempty_participants
  apply (maxShareAtMost_iff _ _).mp
  intro p
  unfold realTable
  exact_mod_cast table_singleton_le Γ r lo hi hlo p

/-- The finite-alphabet relaxation from the manuscript has the band ceiling. -/
theorem finite_ceiling_of_large_models (hr : 3 ≤ r) (hlo : 1 ≤ lo)
    (hlarge : LargeFiniteModels Γ r lo hi) :
    finiteRelaxationValue r Γ ≤ (ceiling r (hi - lo) : ℝ) :=
  (finiteFeasible_of_large_models hr hlo hlarge).finiteRelaxationValue_le.trans
    (realTable_maxShare_le Γ r lo hi hlo)

/-- The same witness bounds the earlier countable-validity relaxation. -/
theorem countable_ceiling_of_large_models (hr : 3 ≤ r) (hlo : 1 ≤ lo)
    (hlarge : LargeFiniteModels Γ r lo hi) :
    relaxationValue r Γ ≤ (ceiling r (hi - lo) : ℝ) := by
  have hF := (finiteFeasible_of_large_models hr hlo hlarge).toFeasibleAtArity
  have hvalue : relaxationValue r Γ ≤ maxShare (realTable Γ r lo hi) :=
    csInf_le (feasibleShareValues_bddBelow Γ r) ⟨_, hF, rfl⟩
  exact hvalue.trans (realTable_maxShare_le Γ r lo hi hlo)

/-- The maximum-share infimum with both finite-alphabet information validity
and the prescribed field's rank constraints. -/
noncomputable def finiteRankRelaxationValue (K : Type*) [Field K] (r : ℕ)
    (Γ : AccessStructure P) : ℝ :=
  sInf {L : ℝ | ∃ F : Finset (Option P) → ℝ, FiniteFeasibleAtArity r Γ F ∧
    RankConstraintsAtArity K r F ∧ maxShare F = L}

/-- Both prescribed-field, rank-strengthened relaxations obey the ceiling
using one and the same explicit table. -/
theorem rank_ceilings_of_large_models (K : Type*) [Field K] (hr : 3 ≤ r) (hlo : 1 ≤ lo)
    (hlarge : LargeFiniteModels Γ r lo hi)
    (hK : (unionBudget r : ℕ∞) < ENat.card K → ModelsOver K Γ r lo hi) :
    finiteRankRelaxationValue K r Γ ≤ (ceiling r (hi - lo) : ℝ) ∧
      rankRelaxationValue K r Γ ≤ (ceiling r (hi - lo) : ℝ) := by
  let F := realTable Γ r lo hi
  have hf : FiniteFeasibleAtArity r Γ F := finiteFeasible_of_large_models hr hlo hlarge
  have hk : RankConstraintsAtArity K r F := rankConstraints_of_large_models K hlarge hK
  have hb := realTable_maxShare_le Γ r lo hi hlo
  let : Nonempty P := Γ.nonempty_participants
  constructor
  · apply le_trans _ hb
    apply csInf_le (a := maxShare F)
    · refine ⟨0, ?_⟩
      rintro L ⟨T, hT, _, rfl⟩
      exact hT.1.maxShare_nonneg
    · exact ⟨F, hf, hk, rfl⟩
  · have hvalue : rankRelaxationValue K r Γ ≤ maxShare F :=
      csInf_le (rankFeasibleShareValues_bddBelow K Γ r)
        ⟨F, ⟨hf.toFeasibleAtArity, hk⟩, rfl⟩
    exact hvalue.trans hb

end BoundedArity.Band
