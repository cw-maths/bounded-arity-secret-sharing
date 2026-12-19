module

public import BoundedArity.Band.Profile
public import BoundedArity.GroupModel

/-! The quantifier order of Proposition 4.3 and its implication for arbitrary
groups of shares and the secret. In a single test the participant spaces and
the secret vector must work for every union of the test groups. -/

@[expose] public section

namespace BoundedArity.Band

variable {P G : Type*} [Fintype P] [DecidableEq P] [DecidableEq G]

def LocalModel (K : Type*) [Field K] (Γ : AccessStructure P)
    (r lo hi : ℕ) (groups : G → Finset P) : Prop :=
  ∃ n : ℕ, ∃ W : P → Submodule K (Fin n → K), ∃ z : Fin n → K,
    z ≠ 0 ∧ ∀ I : Finset G,
      Module.finrank K (jointSubspace W (physicalUnion groups I)) =
        profile r lo hi (physicalUnion groups I).card ∧
      (z ∈ jointSubspace W (physicalUnion groups I) ↔
        Γ.Authorized (physicalUnion groups I))

omit [DecidableEq G] in
/-- The assembly can use any convenient finite-dimensional ambient space. -/
theorem localModel_of_finiteDimensional {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Γ : AccessStructure P} {r lo hi : ℕ} {groups : G → Finset P}
    (W : P → Submodule K V) (z : V) (hz : z ≠ 0)
    (h : ∀ I : Finset G,
      Module.finrank K (jointSubspace W (physicalUnion groups I)) =
        profile r lo hi (physicalUnion groups I).card ∧
      (z ∈ jointSubspace W (physicalUnion groups I) ↔
        Γ.Authorized (physicalUnion groups I))) :
    LocalModel K Γ r lo hi groups := by
  classical
  let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  refine ⟨_, fun p => (W p).map e.toLinearMap, e z, ?_, ?_⟩
  · exact fun he => hz (e.injective (he.trans e.map_zero.symm))
  · intro I
    refine ⟨?_, ?_⟩
    · rw [jointSubspace_finrank_map]
      exact (h I).1
    · rw [jointSubspace_map]
      constructor
      · rintro ⟨x, hx, hxe⟩
        exact (h I).2.mp ((e.injective hxe) ▸ hx)
      · intro hΓ
        exact ⟨z, (h I).2.mpr hΓ, rfl⟩

omit [DecidableEq G] in
theorem LocalModel.groupedRanks {K : Type*} [Field K] {Γ : AccessStructure P}
    {r lo hi : ℕ} (A : G → Finset (Option P))
    (h : LocalModel K Γ r lo hi (fun j => physicalPart (A j))) :
    LinearRankRealizes K (groupProjection (table Γ r lo hi) A) := by
  classical
  obtain ⟨n, W, z, _hz, hw⟩ := h
  let Y := fun j => jointSubspace W (physicalPart (A j))
  refine ⟨n, fullGroupSpace A z Y, ?_⟩
  intro I
  change table Γ r lo hi (I.biUnion A) =
    Module.finrank K (jointSubspace (fullGroupSpace A z Y) I)
  rw [jointSubspace_fullGroupSpace]
  dsimp only [Y]
  rw [jointSubspace_biUnion]
  have hr := (hw I).1
  have hm := (hw I).2
  unfold table
  rw [physicalPart_biUnion]
  change (profile r lo hi _ + (if none ∈ I.biUnion A then _ else 0)) =
    Module.finrank K ((if none ∈ I.biUnion A then Submodule.span K {z} else (⊥ : Submodule K (Fin n → K))) ⊔
      jointSubspace W (physicalUnion (fun j => physicalPart (A j)) I) : Submodule K (Fin n → K))
  split_ifs with hs
  · rw [ite_eq_left hs, finrank_secret_sup, hr, hm]
    rfl
  · rw [ite_eq_right hs, bot_sup_eq, hr, Nat.add_zero]

end BoundedArity.Band
