module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Simultaneous growth of the spans of observed coalitions -/

@[expose] public section

namespace BoundedArity.Band

variable {K E ι P : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- One vector avoids every proper member of the specified family. The
bound applies over finite and infinite fields, even in dimension zero. -/
theorem exists_avoiding_proper (s : Finset ι) (W : ι → Submodule K E)
    (hcard : (s.card : ℕ∞) < ENat.card K) :
    ∃ x : E, ∀ j ∈ s, W j ≠ ⊤ → x ∉ W j := by
  classical
  let t := s.filter fun j => W j ≠ ⊤
  have ht : (t.card : ℕ∞) < ENat.card K :=
    lt_of_le_of_lt (by exact_mod_cast Finset.card_filter_le s _) hcard
  have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
    (Finset.univ : Finset t) (fun j : t => W j.val)
    (fun j => (Finset.mem_filter.mp j.property).2) (by simpa using ht)
  have hex : ∃ x : E, ∀ j : t, x ∉ W j.val := by
    simpa [Set.ssubset_univ_iff, Set.iUnion_eq_univ_iff] using h
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, fun j hj hp => hx ⟨j, Finset.mem_filter.mpr ⟨hj, hp⟩⟩⟩

variable [FiniteDimensional K E] [DecidableEq P]

/-- Given any initial space for each test, one vector per new participant
increases each test's rank by one per participating site, up to saturation.
The single assignment works for all tests simultaneously. -/
theorem extend_observed_spans (tests : Finset ι) (U : ι → Finset P)
    (C : ι → Submodule K E) (T : Finset P)
    (hcard : (tests.card : ℕ∞) < ENat.card K) :
    ∃ x : P → E, ∀ j ∈ tests,
      Module.finrank K (C j ⊔ (T ∩ U j).sup (fun i => K ∙ x i) : Submodule K E) =
        min (Module.finrank K E) (Module.finrank K (C j) + (T ∩ U j).card) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun j _ => ?_⟩
    have hb : (C j ⊔ ((∅ : Finset P) ∩ U j).sup (fun _ => K ∙ (0 : E)) : Submodule K E) = C j := by simp
    rw [hb]
    simp [(C j).finrank_le]
  | @insert i T hi ih =>
    obtain ⟨x, hx⟩ := ih
    let W (j : ι) := C j ⊔ (T ∩ U j).sup (fun a => K ∙ x a)
    obtain ⟨v, hv⟩ := exists_avoiding_proper tests W hcard
    let y := Function.update x i v
    have hold (j : ι) :
        (T ∩ U j).sup (fun a => K ∙ y a) = (T ∩ U j).sup (fun a => K ∙ x a) := by
      apply Finset.sup_congr rfl
      intro a ha
      have hai : a ≠ i := fun heq => hi (heq ▸ (Finset.mem_inter.mp ha).1)
      simp [y, hai]
    refine ⟨y, fun j hj => ?_⟩
    have hw : Module.finrank K (W j) =
        min (Module.finrank K E) (Module.finrank K (C j) + (T ∩ U j).card) := hx j hj
    by_cases hmem : i ∈ U j
    · have heq : insert i T ∩ U j = insert i (T ∩ U j) := by
        ext a
        by_cases ha : a = i <;> simp [ha, hmem]
      have hnot : i ∉ T ∩ U j := fun h => hi (Finset.mem_inter.mp h).1
      rw [heq, Finset.sup_insert, hold, Finset.card_insert_of_notMem hnot]
      have hy : y i = v := by simp [y]
      rw [hy, sup_comm (K ∙ v) _, ← sup_assoc]
      change Module.finrank K (W j ⊔ K ∙ v : Submodule K E) = _
      by_cases hs : W j = ⊤
      · have hs' : (W j ⊔ K ∙ v : Submodule K E) = ⊤ := by rw [hs, top_sup_eq]
        rw [hs, finrank_top] at hw
        rw [hs', finrank_top]
        omega
      · rw [Submodule.finrank_sup_span_singleton (hv j hj hs)]
        have hlt := Submodule.finrank_lt hs
        omega
    · have heq : insert i T ∩ U j = T ∩ U j := by
        ext a
        by_cases ha : a = i <;> simp [ha, hmem]
      rw [heq, hold]
      exact hw

/-- An ordinary block supplies the uniform rank profile, together with a
distinguished nonzero secret vector missed by every small observed span.
The number of avoidance constraints still equals at most the test count. -/
theorem ordinary_block_with_secret [Fintype P] [Nontrivial E]
    (tests : Finset ι) (U : ι → Finset P)
    (hcard : (tests.card : ℕ∞) < ENat.card K) :
    ∃ (x : P → E) (z : E), z ≠ 0 ∧ ∀ j ∈ tests,
      Module.finrank K ((U j).sup (fun i => K ∙ x i) : Submodule K E) =
        min (Module.finrank K E) (U j).card ∧
      (z ∈ (U j).sup (fun i => K ∙ x i) ↔ Module.finrank K E ≤ (U j).card) := by
  classical
  obtain ⟨x, hx⟩ := extend_observed_spans tests U (fun _ => (⊥ : Submodule K E))
    Finset.univ hcard
  let W (j : ι) := (U j).sup (fun i => K ∙ x i)
  have hrank (j : ι) (hj : j ∈ tests) :
      Module.finrank K (W j) = min (Module.finrank K E) (U j).card := by
    have heq : ((⊥ : Submodule K E) ⊔ (Finset.univ ∩ U j).sup (fun i => K ∙ x i)) =
        W j := by simp [W]
    have h := hx j hj
    rw [heq] at h
    simpa using h
  obtain ⟨v, hv⟩ := exists_avoiding_proper tests W hcard
  have hz' : ∃ z : E, z ≠ 0 ∧ ∀ j ∈ tests, W j ≠ ⊤ → z ∉ W j := by
    by_cases ha : ∃ j ∈ tests, W j ≠ ⊤
    · obtain ⟨j, hj, hproper⟩ := ha
      exact ⟨v, fun h => hv j hj hproper (h ▸ (W j).zero_mem), hv⟩
    · obtain ⟨z, hz⟩ := exists_ne (0 : E)
      exact ⟨z, hz, fun j hj hproper => (ha ⟨j, hj, hproper⟩).elim⟩
  obtain ⟨z, hz, havoid⟩ := hz'
  refine ⟨x, z, hz, fun j hj => ⟨hrank j hj, ?_⟩⟩
  change z ∈ W j ↔ _
  by_cases h : Module.finrank K E ≤ (U j).card
  · have htop : W j = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hrank j hj, min_eq_left h])
    simp [htop, h]
  · have hlt : Module.finrank K (W j) < Module.finrank K E := by
      rw [hrank j hj, min_eq_right (by omega)]
      omega
    simp [h, havoid j hj (Submodule.lt_top_of_finrank_lt_finrank hlt).ne]

end BoundedArity.Band
