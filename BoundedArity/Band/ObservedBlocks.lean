module

public import BoundedArity.Band.LabelGeometry
public import BoundedArity.Band.BlockIndex

/-! # Simultaneous geometric witnesses for every block of a fixed grouping -/

@[expose] public section
namespace BoundedArity.Band

variable {P G : Type*} [Fintype P] [DecidableEq P] [Fintype G]
variable {K : Type*} [Field K] {Γ : AccessStructure P} {r lo hi : ℕ}

theorem exists_grouped_blocks (groups : G → Finset P)
    (A : MiddleAllocation (middleSets groups lo hi) r lo hi)
    (hlo : 1 ≤ lo) (hg : Fintype.card G ≤ r) (hK : (unionBudget r : ℕ∞) < ENat.card K) :
    ∃ (x : BlockIndex A → P → CopySpace K lo) (z : BlockIndex A → CopySpace K lo),
      z (padIndex A) ≠ 0 ∧
      (∀ U ∈ observedUnions groups, U.card < lo → ∀ d,
        Module.finrank K (U.sup (fun i => K ∙ x d i) : Submodule K _) = U.card) ∧
      (∀ U ∈ observedUnions groups, lo ≤ U.card → ∀ d,
        Module.finrank K (U.sup (fun i => K ∙ x d i) : Submodule K _) +
          (if deficient A U d then 1 else 0) = lo) ∧
      (∀ U ∈ observedUnions groups, ∀ d, blockLabel A d = none →
        (z d ∈ U.sup (fun i => K ∙ x d i) ↔ lo ≤ U.card)) ∧
      (∀ U ∈ observedUnions groups, lo ≤ U.card → ∀ d V, blockLabel A d = some V →
        (z d ∈ U.sup (fun i => K ∙ x d i) ↔ Γ.Authorized V ∨ ¬ U ⊆ V)) := by
  classical
  have hsize : ((observedUnions groups).card : ℕ∞) < ENat.card K :=
    lt_of_le_of_lt (by exact_mod_cast observedUnions_card_le groups r hg) hK
  choose x z h using fun d : BlockIndex A =>
    geometry_for_label K Γ lo hlo (observedUnions groups) hsize (blockLabel A d)
  refine ⟨x, z, (h (padIndex A)).1 (blockLabel_padIndex A), ?_, ?_, ?_, ?_⟩
  · intro U hU hs d
    exact ((h d).2 U hU).1 hs
  · intro U hU hl d
    have heq : copyLoss (blockLabel A d) U = (if deficient A U d then 1 else 0) := by
      cases d with
      | inl p => simp [copyLoss, deficient, blockLabel]
      | inr p =>
        by_cases hsub : U ⊆ p.1.val <;> simp [copyLoss, deficient, blockLabel, hsub]
    rw [← heq]
    exact ((h d).2 U hU).2.2.1 hl
  · intro U hU d hnone
    by_cases hs : U.card < lo
    · exact iff_of_false (((h d).2 U hU).2.1 hs hnone) (Nat.not_le_of_gt hs)
    · have hl : lo ≤ U.card := by omega
      have hm := ((h d).2 U hU).2.2.2 hl
      exact ⟨fun _ => hl, fun _ => hm.mpr (fun V hV _ => by simp [hnone] at hV)⟩
  · intro U hU hl d V hsome
    have hm := ((h d).2 U hU).2.2.2 hl
    rw [hm, hsome]
    by_cases hsub : U ⊆ V <;> simp [hsub]

end BoundedArity.Band
