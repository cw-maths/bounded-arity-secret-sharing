module

public import UniversalClique.Packing
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Tactic.Linarith

/-!
# Strict Jensen and the projection of a likelihood

Section 2.2 after (6). If a nonnegative integrable score X with integrable
X log X loses zero information upon conditioning, then it agrees almost
everywhere with its conditional expectation. We prove this on general
finite measure spaces by testing conditional Jensen at the midpoint of
X and its conditional expectation. The last theorem combines this with the
packing argument. Its budget and exchangeability hypotheses remain explicit.
-/

@[expose] public section

namespace UniversalClique.Jensen

open MeasureTheory InformationTheory Filter Set

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- The information lost by replacing X by its conditional expectation given m.
The intended integrability requirements are hypotheses of the lemmas below. -/
noncomputable def gap (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * Real.log (X ω) ∂μ) -
    ∫ ω, μ[X | m] ω * Real.log (μ[X | m] ω) ∂μ

/-- Work with the nonnegative function x log x + 1 - x first. -/
private theorem kl_projection (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hK : Integrable (klFun ∘ X) μ) :
    Integrable (klFun ∘ μ[X | m]) μ ∧
      (∫ ω, klFun (μ[X | m] ω) ∂μ) ≤ ∫ ω, klFun (X ω) ∂μ := by
  have h := convexOn_klFun.map_condExp_le hm
    continuous_klFun.continuousOn.lowerSemicontinuousOn h0 isClosed_Ici hX hK
  have hi : Integrable (klFun ∘ μ[X | m]) μ := by
    apply integrable_condExp.mono_nonneg
      (continuous_klFun.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable) _ h
    filter_upwards [condExp_nonneg (m := m) h0] with ω hω using klFun_nonneg hω
  exact ⟨hi, (integral_mono_ae hi integrable_condExp h).trans_eq (integral_condExp hm)⟩

private theorem gap_eq_kl (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hlog : Integrable (fun ω => X ω * Real.log (X ω)) μ) :
    Integrable (klFun ∘ X) μ ∧ gap μ m X =
      (∫ ω, klFun (X ω) ∂μ) - ∫ ω, klFun (μ[X | m] ω) ∂μ := by
  have hK : Integrable (klFun ∘ X) μ := (hlog.add (integrable_const 1)).sub hX
  have hY : Integrable μ[X | m] μ := integrable_condExp
  have hL : Integrable (klFun ∘ μ[X | m]) μ := (kl_projection hm hX h0 hK).1
  have hlog' : Integrable (fun ω => μ[X | m] ω * Real.log (μ[X | m] ω)) μ := by
    apply ((hL.add hY).sub (integrable_const 1)).congr
    filter_upwards with ω
    simp [Function.comp_def, klFun]
  refine ⟨hK, ?_⟩
  unfold gap klFun
  have h1 : Integrable (fun ω => X ω * Real.log (X ω) + 1) μ := hlog.add (integrable_const 1)
  have h2 : Integrable (fun ω => μ[X | m] ω * Real.log (μ[X | m] ω) + 1) μ :=
    hlog'.add (integrable_const 1)
  rw [integral_sub h1 hX, integral_add hlog (integrable_const 1),
      integral_sub h2 hY, integral_add hlog' (integrable_const 1),
      integral_condExp hm]
  ring

theorem gap_nonneg (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hlog : Integrable (fun ω => X ω * Real.log (X ω)) μ) :
    0 ≤ gap μ m X := by
  obtain ⟨hK, heq⟩ := gap_eq_kl hm hX h0 hlog
  rw [heq]
  exact sub_nonneg.mpr (kl_projection hm hX h0 hK).2

/-- Strictness of conditional Jensen for the likelihood information functional. -/
theorem ae_eq_condExp_of_gap_zero (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hlog : Integrable (fun ω => X ω * Real.log (X ω)) μ)
    (hg : gap μ m X = 0) : X =ᵐ[μ] μ[X | m] := by
  obtain ⟨hK, heq⟩ := gap_eq_kl hm hX h0 hlog
  rw [heq, sub_eq_zero] at hg
  let Y := μ[X | m]
  let c := (1/2 : ℝ)
  have hc : 0 < c := by norm_num [c]
  have hc1 : c + c = 1 := by norm_num [c]
  let Z := c • X + c • Y
  let B := c • (klFun ∘ X) + c • (klFun ∘ Y)
  have hY : Integrable Y μ := integrable_condExp
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg h0
  have hZ : Integrable Z μ := (hX.smul c).add (hY.smul c)
  have hZ0 : 0 ≤ᵐ[μ] Z := by
    filter_upwards [h0, hY0] with ω hx hy
    exact add_nonneg (mul_nonneg hc.le hx) (mul_nonneg hc.le hy)
  have hLY : Integrable (klFun ∘ Y) μ := (kl_projection hm hX h0 hK).1
  have hB : Integrable B μ := (hK.smul c).add (hLY.smul c)
  have hle : klFun ∘ Z ≤ᵐ[μ] B := by
    filter_upwards [h0, hY0] with ω hx hy
    exact convexOn_klFun.2 hx hy hc.le hc.le hc1
  have hLZ : Integrable (klFun ∘ Z) μ := by
    apply hB.mono_nonneg (continuous_klFun.comp_aestronglyMeasurable hZ.aestronglyMeasurable) _ hle
    filter_upwards [hZ0] with ω hω using klFun_nonneg hω
  have hcond : μ[Z | m] =ᵐ[μ] Y := by
    filter_upwards [condExp_add (hX.smul c) (hY.smul c) m, condExp_smul (μ := μ) c X m,
      condExp_smul (μ := μ) c Y m, condExp_condExp_of_le (μ := μ) (f := X) (le_refl m) hm]
      with ω hadd hx hy hyy
    change μ[c • X + c • Y | m] ω = μ[X | m] ω
    rw [hadd, Pi.add_apply, hx, hy, Pi.smul_apply, Pi.smul_apply]
    change c • μ[X | m] ω + c • μ[μ[X | m] | m] ω = _
    rw [hyy, ← add_smul, hc1, one_smul]
  have hrev : (∫ ω, B ω ∂μ) ≤ ∫ ω, (klFun ∘ Z) ω ∂μ := by
    calc
      _ = ∫ ω, klFun (Y ω) ∂μ := by
        unfold B
        simp only [Pi.add_apply]
        rw [integral_add (hK.smul c) (hLY.smul c)]
        simp only [Pi.smul_apply, integral_smul]
        simp only [Function.comp_apply, Y]
        rw [hg, ← add_smul, hc1, one_smul]
      _ = ∫ ω, klFun (μ[Z | m] ω) ∂μ := integral_congr_ae (hcond.symm.fun_comp klFun)
      _ ≤ _ := (kl_projection hm hZ hZ0 hLZ).2
  have hequal := (integral_eq_iff_of_ae_le hLZ hB hle).mp
    (le_antisymm (integral_mono_ae hLZ hB hle) hrev)
  filter_upwards [h0, hY0, hequal] with ω hx hy hω
  by_contra hne
  exact (strictConvexOn_klFun.2 hx hy hne hc hc hc1).ne hω

/-- Final implication in (6). A fixed target score X and projection field
m have the same information gap as each t-set U and its field G n U.
If every packing obeys the quadratic budget, X has an m-measurable
representative. The hypotheses are exactly the common-gap property and
the bound on sums, plus elementary integrability and sign conditions. -/
theorem measurable_of_packing_budget {t : ℕ} (ht : 3 ≤ t)
    {C : ℝ} (hC : 0 ≤ C) (hm : m ≤ m₀) (hX : Integrable X μ)
    (h0 : 0 ≤ᵐ[μ] X) (hlog : Integrable (fun ω => X ω * Real.log (X ω)) μ)
    (L : ∀ n, Finset (Fin n) → Ω → ℝ)
    (G : ∀ n, Finset (Fin n) → MeasurableSpace Ω)
    (common : ∀ n U, U.card = t → gap μ (G n U) (L n U) = gap μ m X)
    (budget : ∀ (n : ℕ) (P : Finset (Finset (Fin n))), Packing.IsPacking t P →
      (∑ U ∈ P, gap μ (G n U) (L n U)) ≤ C * (n.choose 2 : ℝ)) :
    AEStronglyMeasurable[m] X μ := by
  have hg := Packing.zero_of_packing_sum ht hC (gap_nonneg hm hX h0 hlog)
    (fun n U => gap μ (G n U) (L n U)) common budget
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr
    (ae_eq_condExp_of_gap_zero hm hX h0 hlog hg).symm

end UniversalClique.Jensen
