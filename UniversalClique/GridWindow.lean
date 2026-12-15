module

public import UniversalClique.GridSubsample

/-!
# Simultaneous finite windows for vertex and edge tests

The size of the vertex alphabet can depend on the depth selected for
the edge predictors. Reserve enough further roles for that alphabet.
Both conclusions then hold on the very same probability space.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset

/-- There is room to place the entire second grid in the extra layers
seen by the full records, avoiding the old prefix and the live endpoints. -/
theorem spare_slots {n D d R : ℕ} (h : d + (D+1)*n ≤ R) :
    ∃ f : Index n D ↪ Index 1 R, ∀ x, ¬ Past d (f x) ∧ Past (d+(D+1)*n) (f x) := by
  let a : Index n D ≃ Fin ((D+1)*n) := Fintype.equivFinOfCardEq (by simp [Index])
  let r (x : Index n D) : Fin R :=
    ⟨d + (a x).val,(Nat.add_lt_add_left (a x).isLt d).trans_le h⟩
  let u (x : Index n D) : Index 1 R := (some (r x),0)
  have hu : Function.Injective u := by
    intro x y hxy
    have he : r x = r y := Option.some.inj (congrArg Prod.fst hxy)
    exact a.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  refine ⟨⟨u,hu⟩,fun x => ⟨?_,r x,rfl,Nat.add_lt_add_left (a x).isLt d⟩⟩
  rintro ⟨s,hs,hl⟩
  have he : r x = s := Option.some.inj hs
  rw [← he] at hl
  exact (Nat.not_lt_of_le (Nat.le_add_right d (a x).val)) hl

theorem joint_window (J Y A : Type) [Fintype J] [Fintype Y] [Fintype A]
    (n : ℕ) (V : ℕ → Type) [∀ d, Fintype (V d)] [∀ d, Nonempty (V d)]
    (e : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (D : ℕ → ℕ) (N : ℕ), e < N ∧ (∀ d, 0 < D d) ∧
      ∀ R ≥ N, ∀ (P W : Type) [Fintype P] [DecidableEq P] [Fintype W] (p : W → ℝ)
        (m : J → W → Finset (P × Bool) → Finset (P × Bool) → Y) (φ : J → Y → A),
        2 * (R+1) ≤ Fintype.card P → (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
        ∃ d : ℕ, e ≤ d ∧ d + (D d+1)*n ≤ N ∧
          (∀ j, Projected (uniform 1 R P p) (sampleMarks (m j)) (φ j) d ((D d+1)*n) ε) ∧
          ∀ (C Z : Type) [Fintype Z] (f : Slots n (D d) ↪ Slots 1 R) (c : C → Slots 1 R)
            (b : W × (C → P) → Finset (P × Bool) → Finset (P × Bool) → Z) (ψ : Z → V d),
            (∀ a, c a ∉ Set.range f) →
            ∃ (l : ℕ) (k : Outside n (D d) Z → Fin n → V d → ℝ), l < D d ∧
              (∀ t i a, 0 ≤ k t i a) ∧ (∀ t i, ∑ a, k t i a = 1) ∧
              ArmRepair.err (uniform 1 R P p) (fun z i => vertex (subMarks f c b) ψ i z)
                (outside (subMarks f c b) l) (fun t r => ∏ i, k t i (r i)) ≤ η := by
  choose D hD H using fun d => vertex_factor n (V d) 0 η hη
  obtain ⟨N,hN,F⟩ := full_span J Y A e (fun d => (D d+1)*n) ε hε
  refine ⟨D,N,hN,hD,?_⟩
  intro R hR P W _ _ _ p m φ hP hp hp1
  have hs : ∑ z, uniform 1 R P p z = 1 := uniform_sum p hp1 (by simpa using hP)
  obtain ⟨d,hd,hbound,hproj⟩ := F R hR _ (uniform 1 R P p) (fun j => sampleMarks (m j))
    φ (uniform_nn p hp) hs (fun j => uniform_exchangeable 1 R p (m j))
  refine ⟨d,hd,hbound,hproj,?_⟩
  intro C Z _ f c b ψ hc
  obtain ⟨l,k,_,hl,hk,hk1,ht⟩ := H d (D d) le_rfl _ Z (uniform 1 R P p) (subMarks f c b)
    ψ (uniform_nn p hp) hs (sub_exchangeable f c b p hc)
  exact ⟨l,k,hl,hk,hk1,ht⟩

end UniversalClique.Grid
