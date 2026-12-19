module

public import BoundedArity.Band.LocalModel
public import BoundedArity.Band.FieldTransfer
public import BoundedArity.RankEntropy

/-! # A one-dimensional secret after enlarging the physical ranks

The physical dimensions acquire a factor `r + 1`. The secret is represented
by a single vector in the resulting base-field space, hence contributes at
most one to every joint rank. -/

@[expose] public section

namespace BoundedArity.Band

variable {P G : Type*} [Fintype P] [DecidableEq P]

/-- The bit table scales the physical ranks and leaves the access correction
equal to zero or one. -/
noncomputable def bitTable (Γ : AccessStructure P) (r lo hi : ℕ)
    (X : Finset (Option P)) : ℕ :=
  (r + 1) * profile r lo hi (physicalPart X).card +
    if none ∈ X then unauthorizedBit Γ (physicalPart X) else 0

theorem bitTable_normalizedAccess (Γ : AccessStructure P) (r lo hi : ℕ)
    (hlo : 1 ≤ lo) : HasNormalizedAccess Γ (fun X => (bitTable Γ r lo hi X : ℝ)) := by
  have h : 0 < lo := hlo
  constructor
  · simp [bitTable, profile, h]
  · intro U
    simp [bitTable]

/-- One field-valued secret vector and all physical ranks of the bit table. -/
def BitModel (K : Type*) [Field K] (Γ : AccessStructure P)
    (r lo hi : ℕ) (groups : G → Finset P) : Prop :=
  ∃ n : ℕ, ∃ W : P → Submodule K (Fin n → K), ∃ z : Fin n → K,
    z ≠ 0 ∧ ∀ I : Finset G,
      Module.finrank K (jointSubspace W (physicalUnion groups I)) =
        (r + 1) * profile r lo hi (physicalUnion groups I).card ∧
      (z ∈ jointSubspace W (physicalUnion groups I) ↔
        Γ.Authorized (physicalUnion groups I))

private theorem bitModel_of_finiteDimensional {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Γ : AccessStructure P} {r lo hi : ℕ} {groups : G → Finset P}
    (W : P → Submodule K V) (z : V) (hz : z ≠ 0)
    (h : ∀ I : Finset G,
      Module.finrank K (jointSubspace W (physicalUnion groups I)) =
        (r + 1) * profile r lo hi (physicalUnion groups I).card ∧
      (z ∈ jointSubspace W (physicalUnion groups I) ↔
        Γ.Authorized (physicalUnion groups I))) :
    BitModel K Γ r lo hi groups := by
  classical
  let e := (Module.finBasis K V).equivFun
  refine ⟨_, fun p => (W p).map e.toLinearMap, e z,
    fun he => hz (e.injective (he.trans e.map_zero.symm)), ?_⟩
  intro I
  refine ⟨?_, ?_⟩
  · rw [jointSubspace_finrank_map]
    exact (h I).1
  · rw [jointSubspace_map]
    constructor
    · rintro ⟨x, hx, hxe⟩
      exact (h I).2.mp ((e.injective hxe) ▸ hx)
    · intro hΓ
      exact ⟨z, (h I).2.mpr hΓ, rfl⟩

/-- Keep the same vector `z` and take its base-field span after restriction
from an extension of degree `r + 1`. -/
theorem bitModel_of_extension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {Γ : AccessStructure P} {r lo hi : ℕ}
    {groups : G → Finset P} (hdeg : Module.finrank K L = r + 1)
    (h : LocalModel L Γ r lo hi groups) : BitModel K Γ r lo hi groups := by
  obtain ⟨n, W, z, hz, hw⟩ := h
  apply bitModel_of_finiteDimensional (fun p => (W p).restrictScalars K) z hz
  intro I
  rw [← jointSubspace_restrictScalars]
  refine ⟨?_, (hw I).2⟩
  let J := jointSubspace W (physicalUnion groups I)
  calc
    Module.finrank K (J.restrictScalars K) =
        Module.finrank K L * Module.finrank L (J.restrictScalars K) :=
      (Module.finrank_mul_finrank K L _).symm
    _ = Module.finrank K L * Module.finrank L J := by
      rw [(Submodule.restrictScalarsEquiv K L (Fin n → L) J).finrank_eq]
    _ = _ := by rw [hdeg, (hw I).1]

/-- Over a field where the original physical model already exists, take
`r + 1` copies and place the secret in the first copy. -/
theorem bitModel_of_copies {K : Type*} [Field K] {Γ : AccessStructure P}
    {r lo hi : ℕ} {groups : G → Finset P} (h : LocalModel K Γ r lo hi groups) :
    BitModel K Γ r lo hi groups := by
  classical
  obtain ⟨n, W, z, hz, hw⟩ := h
  let first : Fin (r + 1) := 0
  let W' := fun p => Submodule.pi Set.univ (fun _ : Fin (r + 1) => W p)
  let z' : Fin (r + 1) → Fin n → K := Pi.single first z
  have hz' : z' ≠ 0 := by
    intro he
    have h0 := congrFun he first
    exact hz (by simpa [z'] using h0)
  apply bitModel_of_finiteDimensional W' z' hz'
  intro I
  have hjoin := jointSubspace_pi (K := K) (V := fun _ : Fin (r + 1) => Fin n → K)
    (fun p _ => W p) (physicalUnion groups I)
  change jointSubspace W' (physicalUnion groups I) = _ at hjoin
  rw [hjoin]
  constructor
  · rw [finrank_piSubmodule]
    simp [(hw I).1]
  · rw [Submodule.mem_pi]
    constructor
    · intro hzI
      apply (hw I).2.mp
      simpa [z'] using hzI first (Set.mem_univ first)
    · intro hΓ j _
      by_cases hj : j = first
      · subst j
        simpa [z'] using (hw I).2.mpr hΓ
      · simp [z', Pi.single_eq_of_ne hj]

/-- For any finite base field, an extension of degree `r + 1` is large
enough for every test on `r` groups. -/
theorem finite_bitModel_of_large_fields (K : Type*) [Field K] [Finite K]
    {Γ : AccessStructure P} {r lo hi : ℕ} {groups : G → Finset P}
    (hlarge : ∀ (L : Type) [Field L] [Finite L], (unionBudget r : ℕ∞) < ENat.card L →
      LocalModel L Γ r lo hi groups) : BitModel K Γ r lo hi groups := by
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let L := FiniteField.Extension K (ringChar K) (r + 1)
  apply bitModel_of_extension (L := L) (FiniteField.finrank_extension K (ringChar K) (r + 1))
  apply hlarge
  rw [ENat.card_eq_coe_natCard]
  change ((2 ^ r : ℕ) : ℕ∞) < (Nat.card (FiniteField.Extension K (ringChar K) (r + 1)) : ℕ∞)
  rw [FiniteField.natCard_extension]
  exact_mod_cast (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r))
    (Nat.pow_le_pow_left (Finite.one_lt_card : 2 ≤ Nat.card K) (r + 1)))

private theorem bit_rank_identity {K : Type*} [Field K] {Γ : AccessStructure P}
    {r lo hi n : ℕ} (A : G → Finset (Option P))
    (W : P → Submodule K (Fin n → K)) (z : Fin n → K)
    (hw : ∀ I : Finset G,
      Module.finrank K (jointSubspace W (physicalUnion (fun j => physicalPart (A j)) I)) =
        (r + 1) * profile r lo hi (physicalUnion (fun j => physicalPart (A j)) I).card ∧
      (z ∈ jointSubspace W (physicalUnion (fun j => physicalPart (A j)) I) ↔
        Γ.Authorized (physicalUnion (fun j => physicalPart (A j)) I))) (I : Finset G) :
    groupProjection (bitTable Γ r lo hi) A I = Module.finrank K (jointSubspace
      (fullGroupSpace A z (fun j => jointSubspace W (physicalPart (A j)))) I) := by
  classical
  change bitTable Γ r lo hi (I.biUnion A) = _
  rw [jointSubspace_fullGroupSpace]
  rw [jointSubspace_biUnion]
  unfold bitTable
  rw [physicalPart_biUnion]
  change ((r + 1) * profile r lo hi _ + (if none ∈ I.biUnion A then _ else 0)) =
    Module.finrank K ((if none ∈ I.biUnion A then Submodule.span K {z} else (⊥ : Submodule K (Fin n → K))) ⊔
      jointSubspace W (physicalUnion (fun j => physicalPart (A j)) I) : Submodule K (Fin n → K))
  split_ifs with hs
  · rw [ite_eq_left hs, finrank_secret_sup, (hw I).1, (hw I).2]
    rfl
  · rw [ite_eq_right hs, bot_sup_eq, (hw I).1, Nat.add_zero]

theorem BitModel.groupedRanks {K : Type*} [Field K] {Γ : AccessStructure P}
    {r lo hi : ℕ} (A : G → Finset (Option P))
    (h : BitModel K Γ r lo hi (fun j => physicalPart (A j))) :
    LinearRankRealizes K (groupProjection (bitTable Γ r lo hi) A) := by
  obtain ⟨n, W, z, _, hw⟩ := h
  exact ⟨n, fullGroupSpace A z (fun j => jointSubspace W (physicalPart (A j))),
    bit_rank_identity A W z hw⟩

/-- Binary local models give the exact bit table as ordinary finite
joint entropies, without any normalization. -/
theorem BitModel.exactEntropy [Fintype G] {Γ : AccessStructure P} {r lo hi : ℕ}
    (A : G → Finset (Option P))
    (h : BitModel (ZMod 2) Γ r lo hi (fun j => physicalPart (A j))) :
    IsFiniteEntropyTable.{_,0} (fun I => ((groupProjection (bitTable Γ r lo hi) A I : ℕ) : ℝ)) :=
  binary_rank_entropy_checkpoint _ (h.groupedRanks A)

/-- The distribution used simultaneously for all the observations of a local
test is uniform on its ambient dual space. -/
noncomputable def uniformFunctional (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] : PMF (Module.Dual K V) :=
  let := finiteVectorSpaceFintype K (Module.Dual K V)
  uniformPMF (Module.Dual K V)

/-- Evaluating a uniform functional at any fixed nonzero vector gives a
uniform element of the base field. For the binary field this is a fair bit. -/
theorem uniformFunctional_eval {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (z : V) (hz : z ≠ 0) :
    (uniformFunctional K V).map (fun φ => φ z) = uniformPMF K := by
  classical
  let := finiteVectorSpaceFintype K (Module.Dual K V)
  let e := Module.Dual.eval K V z
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hz
  have hsur : Function.Surjective e := by
    intro k
    refine ⟨k • φ, ?_⟩
    change k * φ z = k
    rw [hφ, mul_one]
  ext k
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ k),
    ← ENNReal.ofReal_toReal ((uniformPMF K).apply_ne_top k)]
  apply congrArg ENNReal.ofReal
  change (((uniformPMF (Module.Dual K V)).map e) k).toReal = _
  rw [map_uniformPMF_linear_toReal]
  simp [LinearMap.range_eq_top.mpr hsur, uniformPMF_apply]

/-- The same latent functional yields both the uniform bit and the exact
entropies of all grouped observations of the chosen test. Groups containing
the secret use its one-dimensional span in `fullGroupSpace`. -/
theorem BitModel.uniformBitWitness {Γ : AccessStructure P} {r lo hi : ℕ}
    (A : G → Finset (Option P)) (h : BitModel (ZMod 2) Γ r lo hi (fun j => physicalPart (A j))) :
    ∃ n, ∃ W : P → Submodule (ZMod 2) (Fin n → ZMod 2), ∃ z : Fin n → ZMod 2,
      (uniformFunctional (ZMod 2) (Fin n → ZMod 2)).map (fun φ => φ z) = uniformPMF (ZMod 2) ∧
      ∀ I : Finset G, pmfEntropyReal ((uniformFunctional (ZMod 2) (Fin n → ZMod 2)).map
        (observationJointMap (fullGroupSpace A z (fun j => jointSubspace W (physicalPart (A j)))) I)) =
        ((groupProjection (bitTable Γ r lo hi) A I : ℕ) : ℝ) := by
  classical
  obtain ⟨n, W, z, hz, hw⟩ := h
  refine ⟨n, W, z, uniformFunctional_eval z hz, ?_⟩
  intro I
  let Y := fullGroupSpace A z (fun j => jointSubspace W (physicalPart (A j)))
  let := finiteVectorSpaceFintype (ZMod 2) (Module.Dual (ZMod 2) (Fin n → ZMod 2))
  let : ∀ j : I, Fintype (Module.Dual (ZMod 2) (Y j)) :=
    fun j => finiteVectorSpaceFintype (ZMod 2) _
  change pmfEntropyReal ((uniformPMF _).map (observationJointMap Y I)) = _
  rw [pmfEntropyReal_map_uniform_linearMap, observationJointMap_finrank, bit_rank_identity A W z hw I]
  change (Module.finrank (ZMod 2) (jointSubspace Y I) : ℝ) *
    (Real.log (Fintype.card (ZMod 2)) / Real.log 2) = _
  rw [ZMod.card]
  norm_num only [Nat.cast_ofNat]
  rw [div_self (ne_of_gt log_two_pos), mul_one]

end BoundedArity.Band
