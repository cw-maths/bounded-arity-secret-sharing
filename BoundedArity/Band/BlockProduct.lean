module

public import BoundedArity.Band.LocalModel

/-! # Assembling the block vectors into physical participant spaces -/

@[expose] public section

namespace BoundedArity.Band

variable {K E D P G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Fintype D]

/-- The coalition subspace when each participant may take independent linear
combinations of its vectors in the separate blocks. -/
theorem jointSubspace_block_product (x : D → P → E) (U : Finset P) :
    jointSubspace (fun i => Submodule.pi Set.univ (fun d => K ∙ x d i)) U =
      Submodule.pi Set.univ (fun d => U.sup (fun i => K ∙ x d i)) := by
  rw [jointSubspace_pi]
  simp only [jointSubspace, Finset.sup_eq_iSup]

variable [FiniteDimensional K E] [Fintype P] [DecidableEq P]

/-- The numerical sum of the block ranks and componentwise access to the
secret suffice for the actual simultaneous local model. -/
theorem localModel_of_block_sum {Γ : AccessStructure P} {r lo hi : ℕ}
    {groups : G → Finset P} (x : D → P → E) (z : D → E) (hz : ∃ d, z d ≠ 0)
    (hr : ∀ I : Finset G, (∑ d, Module.finrank K
      ((physicalUnion groups I).sup (fun i => K ∙ x d i) : Submodule K E)) =
      profile r lo hi (physicalUnion groups I).card)
    (hm : ∀ I : Finset G, (∀ d, z d ∈ (physicalUnion groups I).sup (fun i => K ∙ x d i)) ↔
      Γ.Authorized (physicalUnion groups I)) : LocalModel K Γ r lo hi groups := by
  classical
  apply localModel_of_finiteDimensional (fun i => Submodule.pi Set.univ (fun d => K ∙ x d i)) z
  · obtain ⟨d, hd⟩ := hz
    exact fun h => hd (congrFun h d)
  · intro I
    rw [jointSubspace_block_product, finrank_piSubmodule]
    exact ⟨hr I, by simpa [Submodule.mem_pi] using hm I⟩

end BoundedArity.Band
