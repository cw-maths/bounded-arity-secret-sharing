module

public import UniversalClique.Jensen

/-!
# Invariance of the information gap under relabeling

A measure-preserving isomorphism transports the score and the conditioning
field together. This supplies the equal-gap hypothesis used in Section 2.2
when the relabelings are available on the native array.
-/

@[expose] public section

namespace UniversalClique.Jensen

open MeasureTheory Filter

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- Conditioning commutes almost everywhere with a measure-preserving relabeling
if the conditioning field is pulled back along the same map. -/
theorem condExp_relabel (hm : m ≤ m₀) (hX : Integrable X μ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    μ[X ∘ e | m.comap e] =ᵐ[μ] μ[X | m] ∘ e := by
  have hm' : m.comap e ≤ m₀ :=
    (MeasurableSpace.comap_mono hm).trans he.measurable.comap_le
  have hi : Integrable (μ[X | m] ∘ e) μ :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr integrable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm'
    ((he.integrable_comp_emb e.measurableEmbedding).mpr hX) (fun _ _ _ => hi.integrableOn) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ _
    simp only [Function.comp_apply]
    rw [he.setIntegral_preimage_emb e.measurableEmbedding,
      he.setIntegral_preimage_emb e.measurableEmbedding, setIntegral_condExp hm hX hs]
  · exact (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

theorem gap_relabel (hm : m ≤ m₀) (hX : Integrable X μ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    gap μ (m.comap e) (X ∘ e) = gap μ m X := by
  unfold gap
  congr 1
  · exact he.integral_comp' (fun ω => X ω * Real.log (X ω))
  · refine Eq.trans ?_
      (he.integral_comp' (fun ω => μ[X | m] ω * Real.log (μ[X | m] ω)))
    apply integral_congr_ae
    filter_upwards [condExp_relabel hm hX e he] with ω hω
    rw [hω]
    rfl

/-- A version of the post-(6) implication that takes actual relabelings instead
of a separate scalar equality for each block. It does not assume strict
positivity of any likelihood. -/
theorem measurable_of_relabelled_budget {t : ℕ} (ht : 3 ≤ t)
    {C : ℝ} (hC : 0 ≤ C) (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hlog : Integrable (fun ω => X ω * Real.log (X ω)) μ)
    (L : ∀ n, Finset (Fin n) → Ω → ℝ)
    (G : ∀ n, Finset (Fin n) → MeasurableSpace Ω)
    (exchange : ∀ n U, U.card = t → ∃ e : Ω ≃ᵐ Ω,
      MeasurePreserving e μ μ ∧ L n U = X ∘ e ∧ G n U = m.comap e)
    (budget : ∀ (n : ℕ) (P : Finset (Finset (Fin n))), Packing.IsPacking t P →
      (∑ U ∈ P, gap μ (G n U) (L n U)) ≤ C * (n.choose 2 : ℝ)) :
    AEStronglyMeasurable[m] X μ := by
  refine measurable_of_packing_budget ht hC hm hX h0 hlog L G ?_ budget
  intro n U hU
  obtain ⟨e, he, hL, hG⟩ := exchange n U hU
  rw [hL, hG]
  exact gap_relabel hm hX e he

end UniversalClique.Jensen
