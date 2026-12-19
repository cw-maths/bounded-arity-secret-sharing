module

public import BoundedArity.Band.GreedyGeometry

/-! # Two phases of one distinguished block

The first choice of columns is performed inside a fixed subspace H. Its
coalition spans are carried by inclusion into the ambient space. Extending
these initial spans on the remaining sites produces a single assignment on
all sites, with an exact formula simultaneously for the observed coalitions.
-/

@[expose] public section

namespace BoundedArity.Band

variable {K E ι P : Type*} [Field K] [AddCommGroup E] [Module K E]
variable [FiniteDimensional K E] [Fintype P] [DecidableEq P]

omit [FiniteDimensional K E] [Fintype P] in
private theorem map_family_span (H : Submodule K E) (a : P → H) (s : Finset P) :
    (s.sup (fun i => K ∙ a i)).map H.subtype = s.sup (fun i => K ∙ (a i : E)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sup_insert, Submodule.map_sup, Submodule.map_span, ih]

/-- The full span formula. The same vector at each site works for all tests. -/
theorem exists_two_phase_block (tests : Finset ι) (U : ι → Finset P)
    (V : Finset P) (H : Submodule K E) (hcard : (tests.card : ℕ∞) < ENat.card K) :
    ∃ x : P → E, (∀ i ∈ V, x i ∈ H) ∧ ∀ j ∈ tests,
      Module.finrank K ((U j).sup (fun i => K ∙ x i) : Submodule K E) =
        min (Module.finrank K E) (min (Module.finrank K H) (V ∩ U j).card + (U j \ V).card) := by
  classical
  obtain ⟨a, ha⟩ := extend_observed_spans tests U (fun _ => (⊥ : Submodule K H)) V hcard
  let C (j : ι) : Submodule K E := (V ∩ U j).sup (fun i => K ∙ (a i : E))
  have rankC (j : ι) (hj : j ∈ tests) :
      Module.finrank K (C j) = min (Module.finrank K H) (V ∩ U j).card := by
    change Module.finrank K ((V ∩ U j).sup (fun i => K ∙ (a i : E)) : Submodule K E) = _
    rw [← map_family_span H a, Submodule.finrank_map_subtype_eq]
    have heq : (⊥ : Submodule K H) ⊔ (V ∩ U j).sup (fun i => K ∙ a i) = (V ∩ U j).sup (fun i => K ∙ a i) := bot_sup_eq _
    have h := ha j hj
    rw [heq] at h
    simpa using h
  obtain ⟨b, hb⟩ := extend_observed_spans tests U C (Finset.univ \ V) hcard
  let x : P → E := fun i => if i ∈ V then (a i : E) else b i
  refine ⟨x, fun i hi => by simp [x, hi], ?_⟩
  intro j hj
  have inside : (V ∩ U j).sup (fun i => K ∙ x i) = C j := by
    apply Finset.sup_congr rfl
    intro i hi
    simp [x, (Finset.mem_inter.mp hi).1]
  have outside : (U j \ V).sup (fun i => K ∙ x i) = (U j \ V).sup (fun i => K ∙ b i) := by
    apply Finset.sup_congr rfl
    intro i hi
    simp [x, (Finset.mem_sdiff.mp hi).2]
  have partition : (V ∩ U j) ∪ (U j \ V) = U j := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have diff : (Finset.univ \ V) ∩ U j = U j \ V := by
    ext i
    simp [and_comm]
  have span_partition : (U j).sup (fun i => K ∙ x i) = C j ⊔ (U j \ V).sup (fun i => K ∙ b i) := by
    calc
      _ = ((V ∩ U j) ∪ (U j \ V)).sup (fun i => K ∙ x i) := congrArg (fun s : Finset P => s.sup (fun i => K ∙ x i)) partition.symm
      _ = _ := by rw [Finset.sup_union, inside, outside]
  rw [span_partition, ← rankC j hj]
  have h := hb j hj
  rw [diff] at h
  exact h

/-- If H has codimension one, the three demanded conclusions hold for one
assignment: small coalitions have independent columns, large contained
coalitions span H, and large coalitions meeting the complement span E. -/
theorem exists_hyperplane_block (tests : Finset ι) (U : ι → Finset P)
    (V : Finset P) (H : Submodule K E) (hyp : Module.finrank K H + 1 = Module.finrank K E)
    (hcard : (tests.card : ℕ∞) < ENat.card K) :
    ∃ x : P → E, ∀ j ∈ tests,
      ((U j).card < Module.finrank K E →
        Module.finrank K ((U j).sup (fun i => K ∙ x i) : Submodule K E) = (U j).card) ∧
      (Module.finrank K E ≤ (U j).card → U j ⊆ V →
        (U j).sup (fun i => K ∙ x i) = H) ∧
      (Module.finrank K E ≤ (U j).card → ¬ U j ⊆ V →
        (U j).sup (fun i => K ∙ x i) = ⊤) := by
  classical
  obtain ⟨x, hx, ranks⟩ := exists_two_phase_block tests U V H hcard
  refine ⟨x, fun j hj => ?_⟩
  have rk := ranks j hj
  have cards : (V ∩ U j).card + (U j \ V).card = (U j).card := by
    simpa only [Finset.inter_comm] using Finset.card_inter_add_card_sdiff (U j) V
  refine ⟨fun hs => by omega, ?_, ?_⟩
  · intro hlarge hsub
    have noOutside : (U j \ V).card = 0 := by rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; rfl
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Finset.sup_le fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr (hx i (hsub hi))
    · omega
  · intro hlarge hcross
    have hasOutside := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hcross)
    apply Submodule.eq_top_of_finrank_eq
    omega

end BoundedArity.Band
