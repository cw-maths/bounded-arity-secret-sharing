module

public import BoundedArity.Band.BlockIndex
public import BoundedArity.Band.BlockProduct

/-!
# Adding the ranks and testing the secret across all copies

Each deficient copy loses one dimension. Counting these losses gives the
global profile. The ordinary copy witnesses privacy below the band, and a
middle coalition has a copy of its own which detects its access decision.
-/

@[expose] public section

namespace BoundedArity.Band

variable {P G : Type*} [DecidableEq P] [Fintype G] {r lo hi : ℕ}

theorem block_rank_total (B : G → Finset P)
    (A : MiddleAllocation (middleSets B lo hi) r lo hi) (U : Finset P)
    (hU : U ∈ observedUnions B) (n : BlockIndex A → ℕ)
    (hsmall : U.card < lo → ∀ d, n d = U.card)
    (hwide : lo ≤ U.card → ∀ d, n d + (if deficient A U d then 1 else 0) = lo) :
    (∑ d, n d) = profile r lo hi U.card := by
  classical
  have sumConst (t : ℕ) : (∑ _d : BlockIndex A, t) = ceiling r (hi - lo) * t := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockIndex_card A, Nat.cast_id]
  by_cases hs : U.card < lo
  · calc
      (∑ d, n d) = ∑ _d : BlockIndex A, U.card := Finset.sum_congr rfl (fun d _ => hsmall hs d)
      _ = profile r lo hi U.card := by simpa only [profile, ite_eq_left hs] using sumConst U.card
  have hl : lo ≤ U.card := Nat.le_of_not_gt hs
  have ht : (∑ d, n d) + (Finset.univ.filter (deficient A U)).card =
      ceiling r (hi - lo) * lo := by
    calc
      _ = (∑ d, n d) + ∑ d, (if deficient A U d then 1 else 0) := by
        exact congrArg (fun t : ℕ => (∑ d, n d) + t)
          (Finset.sum_boole (R := ℕ) (deficient A U) Finset.univ).symm
      _ = ∑ d, (n d + (if deficient A U d then 1 else 0)) := Finset.sum_add_distrib.symm
      _ = ∑ _d : BlockIndex A, lo := Finset.sum_congr rfl (fun d _ => hwide hl d)
      _ = _ := sumConst lo
  by_cases hu : U.card ≤ hi
  · have hmid := mem_middleSets.mpr ⟨hU, hl, hu⟩
    rw [count_deficient_middle A hmid] at ht
    simp only [profile, ite_eq_right hs, ite_eq_left hu]
    omega
  · have hhigh : hi < U.card := Nat.lt_of_not_ge hu
    have hsize : ∀ V ∈ middleSets B lo hi, V.card ≤ hi := fun _ hV => (mem_middleSets.mp hV).2.2
    rw [count_deficient_large A hsize hhigh, Nat.add_zero] at ht
    simpa only [profile, ite_eq_right hs, ite_eq_right hu] using ht

variable [Fintype P] {Γ : AccessStructure P}

theorem block_secret_iff (B : G → Finset P)
    (A : MiddleAllocation (middleSets B lo hi) r lo hi) (hband : OnBand Γ lo hi)
    (U : Finset P) (hU : U ∈ observedUnions B) (mem : BlockIndex A → Prop)
    (hordinary : ∀ d, blockLabel A d = none → (mem d ↔ lo ≤ U.card))
    (hspecial : lo ≤ U.card → ∀ d V, blockLabel A d = some V →
      (mem d ↔ Γ.Authorized V ∨ ¬ U ⊆ V)) :
    (∀ d, mem d) ↔ Γ.Authorized U := by
  classical
  by_cases hs : U.card < lo
  · apply iff_of_false _ (hband.small_private U hs)
    intro hall
    exact hs.not_ge ((hordinary (padIndex A) (blockLabel_padIndex A)).mp (hall _))
  have hl : lo ≤ U.card := Nat.le_of_not_gt hs
  constructor
  · intro hall
    by_cases hu : U.card ≤ hi
    · have hmid := mem_middleSets.mpr ⟨hU, hl, hu⟩
      obtain ⟨d, hd⟩ := exists_blockLabel_eq_some A hmid
      exact ((hspecial hl d U hd).mp (hall d)).resolve_right (fun h => h Finset.Subset.rfl)
    · exact hband.large_authorized U (Nat.lt_of_not_ge hu)
  · intro hΓ d
    cases hd : blockLabel A d with
    | none => exact (hordinary d hd).mpr hl
    | some V =>
      apply (hspecial hl d V hd).mpr
      by_cases hUV : U ⊆ V
      · exact Or.inl (Γ.upward_closed hUV hΓ)
      · exact Or.inr hUV

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- Assemble the actual vectors once the one-block rank and membership
statements hold on the observed unions. -/
theorem localModel_of_labelled_blocks (B : G → Finset P)
    (A : MiddleAllocation (middleSets B lo hi) r lo hi) (hband : OnBand Γ lo hi)
    (x : BlockIndex A → P → E) (z : BlockIndex A → E) (hz : z (padIndex A) ≠ 0)
    (hsmall : ∀ U ∈ observedUnions B, U.card < lo → ∀ d,
      Module.finrank K (U.sup (fun i => K ∙ x d i) : Submodule K E) = U.card)
    (hwide : ∀ U ∈ observedUnions B, lo ≤ U.card → ∀ d,
      Module.finrank K (U.sup (fun i => K ∙ x d i) : Submodule K E) +
        (if deficient A U d then 1 else 0) = lo)
    (hordinary : ∀ U ∈ observedUnions B, ∀ d, blockLabel A d = none →
      (z d ∈ U.sup (fun i => K ∙ x d i) ↔ lo ≤ U.card))
    (hspecial : ∀ U ∈ observedUnions B, lo ≤ U.card → ∀ d V, blockLabel A d = some V →
      (z d ∈ U.sup (fun i => K ∙ x d i) ↔ Γ.Authorized V ∨ ¬ U ⊆ V)) :
    LocalModel K Γ r lo hi B := by
  apply localModel_of_block_sum x z ⟨padIndex A, hz⟩
  · intro I
    let U := physicalUnion B I
    have hU : U ∈ observedUnions B := mem_observedUnions.mpr ⟨I, rfl⟩
    exact block_rank_total B A U hU _ (hsmall U hU) (hwide U hU)
  · intro I
    let U := physicalUnion B I
    have hU : U ∈ observedUnions B := mem_observedUnions.mpr ⟨I, rfl⟩
    exact block_secret_iff B A hband U hU _ (hordinary U hU) (hspecial U hU)

end BoundedArity.Band
