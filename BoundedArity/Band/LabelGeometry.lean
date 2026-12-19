module

public import BoundedArity.Band.HyperplaneBlock
public import BoundedArity.Band.MiddleSets
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Ordinary and marked blocks in one coordinate space -/

@[expose] public section
namespace BoundedArity.Band

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A coordinate line and the remaining coordinates. The line makes the
ambient nontrivial even when the lower threshold is one. -/
abbrev CopySpace (K : Type*) (lo : ℕ) := K × (Fin (lo - 1) → K)

/-- The dimension loss in a labelled block for a coalition above the lower threshold. -/
def copyLoss (label : Option (Finset P)) (U : Finset P) : ℕ :=
  label.elim 0 fun V => if U ⊆ V then 1 else 0

variable (K : Type*) [Field K]

/-- Both types of blocks have the prescribed small-set ranks. Ordinary blocks
also protect the secret from all small sets. Above the lower threshold, a block
loses one dimension precisely when its label contains the coalition. -/
theorem geometry_for_label (Γ : AccessStructure P) (lo : ℕ) (hlo : 1 ≤ lo)
    (tests : Finset (Finset P)) (hcard : (tests.card : ℕ∞) < ENat.card K)
    (label : Option (Finset P)) :
    ∃ (x : P → CopySpace K lo) (z : CopySpace K lo),
      (label = none → z ≠ 0) ∧ ∀ U ∈ tests,
        (U.card < lo → Module.finrank K (U.sup (fun i => K ∙ x i) : Submodule K _) = U.card) ∧
        (U.card < lo → label = none → z ∉ U.sup (fun i => K ∙ x i)) ∧
        (lo ≤ U.card →
          Module.finrank K (U.sup (fun i => K ∙ x i) : Submodule K _) + copyLoss label U = lo) ∧
        (lo ≤ U.card → (z ∈ U.sup (fun i => K ∙ x i) ↔
          ∀ V, label = some V → U ⊆ V → Γ.Authorized V)) := by
  classical
  let E := CopySpace K lo
  let Y := Fin (lo - 1) → K
  have dimY : Module.finrank K Y = lo - 1 := by simp [Y]
  have dimE : Module.finrank K E = lo := by
    change Module.finrank K (K × Y) = lo
    rw [Module.finrank_prod, dimY, Module.finrank_self]
    omega
  cases label with
  | none =>
    obtain ⟨x, z, hz, h⟩ := ordinary_block_with_secret (K := K) (E := E) tests id hcard
    refine ⟨x, z, fun _ => hz, fun U hU => ?_⟩
    have hh := h U hU
    change Module.finrank K (U.sup (fun i => K ∙ x i) : Submodule K E) =
      min (Module.finrank K E) U.card ∧
      (z ∈ U.sup (fun i => K ∙ x i) ↔ Module.finrank K E ≤ U.card) at hh
    rw [dimE] at hh
    refine ⟨fun hs => hh.1.trans (min_eq_right hs.le), ?_, ?_, ?_⟩
    · exact fun hs _ hmem => (Nat.not_le_of_gt hs) (hh.2.mp hmem)
    · intro hlarge
      simpa [copyLoss, min_eq_left hlarge] using hh.1
    · exact fun hlarge => ⟨fun _ _ hnone => by simp at hnone, fun _ => hh.2.mpr hlarge⟩
  | some V =>
    let H : Submodule K E := (LinearMap.inr K K Y).range
    have dimH : Module.finrank K H = lo - 1 :=
      (LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := K) (M := K) (M₂ := Y))).trans dimY
    have hyp : Module.finrank K H + 1 = Module.finrank K E := by omega
    let e : E := (1,0)
    have he : e ∉ H := by
      intro he
      obtain ⟨v, hv⟩ := he
      have hh := congrArg Prod.fst hv
      simp [e, LinearMap.inr_apply] at hh
    obtain ⟨x, h⟩ := exists_hyperplane_block tests id V H hyp hcard
    let z : E := if Γ.Authorized V then 0 else e
    refine ⟨x, z, (fun hn => by cases hn), fun U hU => ?_⟩
    have hh := h U hU
    change (U.card < Module.finrank K E → Module.finrank K
      (U.sup (fun i => K ∙ x i) : Submodule K E) = U.card) ∧
      (Module.finrank K E ≤ U.card → U ⊆ V → U.sup (fun i => K ∙ x i) = H) ∧
      (Module.finrank K E ≤ U.card → ¬U ⊆ V → U.sup (fun i => K ∙ x i) = ⊤) at hh
    rw [dimE] at hh
    refine ⟨hh.1, (fun _ hn => by cases hn), ?_, ?_⟩
    · intro hl
      by_cases hsub : U ⊆ V
      · rw [hh.2.1 hl hsub, dimH]
        simp [copyLoss, hsub]
        omega
      · rw [hh.2.2 hl hsub, finrank_top, dimE]
        simp [copyLoss, hsub]
    · intro hl
      by_cases hsub : U ⊆ V
      · rw [hh.2.1 hl hsub]
        by_cases auth : Γ.Authorized V <;> simp [z, auth, he, hsub]
      · rw [hh.2.2 hl hsub]
        simp [hsub]

end BoundedArity.Band
