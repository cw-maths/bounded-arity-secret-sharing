module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Orthogonality from approximate anchor swaps

A measure-preserving relabeling almost fixes the centered variable in L¹
and moves the other observations arbitrarily close to the conditioning
field. It follows that the centered variable is orthogonal to those
observations. Applying this one factor at a time gives the unit product
expectation in the packing test. The existence of such relabelings for
a particular limiting array is a separate combinatorial obligation.
-/

@[expose] public section

namespace UniversalClique.Anchor

open MeasureTheory Filter Finset

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- At each precision the same relabeling must accomplish both approximations.
No assertion about a pointwise limit of the relabelings is made. -/
def Swappable (μ : Measure Ω) (m : MeasurableSpace Ω) (u h : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (e : @MeasurableEquiv Ω Ω m₀ m₀) (g : Ω → ℝ),
    @MeasurePreserving Ω Ω m₀ m₀ e μ μ ∧ Integrable g μ ∧ AEStronglyMeasurable[m] g μ ∧
    (∫ ω, |u (e ω) - u ω| ∂μ) < ε ∧ (∫ ω, |h (e ω) - g ω| ∂μ) < ε

private theorem bdd_left {u h : Ω → ℝ}
    (hu : Integrable u μ) (hu1 : ∀ᵐ ω ∂μ, |u ω| ≤ 1) (hh : Integrable h μ) :
    Integrable (u * h) μ := by
  exact hh.bdd_mul hu.aestronglyMeasurable (c := 1) (by simpa using hu1)

/-- An L¹ formulation of the anchor swap argument. -/
theorem integral_mul_eq_zero [IsFiniteMeasure μ] {u h : Ω → ℝ}
    (hm : m ≤ m₀) (hu : Integrable u μ) (hu1 : ∀ᵐ ω ∂μ, |u ω| ≤ 1)
    (hcenter : μ[u | m] =ᵐ[μ] 0)
    (hh : Integrable h μ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ ω ∂μ, |h ω| ≤ B)
    (hswap : Swappable μ m u h) : (∫ ω, u ω * h ω ∂μ) = 0 := by
  by_contra hne
  let A := |∫ ω, u ω * h ω ∂μ|
  have hA : 0 < A := abs_pos.mpr hne
  let ε := A / (B+1)
  have hpos : 0 < B+1 := by linarith
  have heps : 0 < ε := div_pos hA hpos
  obtain ⟨e, g, he, hg, hgm, hfix, hmove⟩ := hswap ε heps
  have hug := bdd_left hu hu1 hg
  have hz : (∫ ω, (u * g) ω ∂μ) = 0 := by
    rw [← integral_condExp hm (f := u * g)]
    apply integral_eq_zero_of_ae
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right hgm hug hu, hcenter]
      with ω hp hω
    rw [hp, Pi.mul_apply, hω, Pi.zero_apply, zero_mul]
  have hcomp := (he.integrable_comp_emb e.measurableEmbedding).mpr (bdd_left hu hu1 hh)
  have hu' := (he.integrable_comp_emb e.measurableEmbedding).mpr hu
  have hh' := (he.integrable_comp_emb e.measurableEmbedding).mpr hh
  have hfixi := (hu'.sub hu).abs.const_mul B
  have hmovei := (hh'.sub hg).abs
  let d := ((u * h) ∘ e) - u * g
  have halg : A = |∫ ω, d ω ∂μ| := by
    simp only [d, Pi.sub_apply]
    rw [integral_sub hcomp hug, hz, sub_zero, Function.comp_def, he.integral_comp' (u * h)]
    rfl
  have hle : (fun ω => |d ω|) ≤ᵐ[μ]
      (fun ω => B * |u (e ω) - u ω| + |h (e ω) - g ω|) := by
    filter_upwards [he.quasiMeasurePreserving.ae hb, hu1] with ω hω hv
    calc
      _ ≤ |u (e ω) * h (e ω) - u ω * h (e ω)| + |u ω * h (e ω) - u ω * g ω| :=
        abs_sub_le _ _ _
      _ ≤ _ := by
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, mul_comm B]
        exact add_le_add (mul_le_mul_of_nonneg_left hω (abs_nonneg _))
          (mul_le_of_le_one_left (abs_nonneg _) hv)
  have hupper := integral_mono_ae (hcomp.sub hug).abs (hfixi.add hmovei) hle
  simp only [Pi.add_apply] at hupper
  rw [integral_add hfixi hmovei, integral_const_mul] at hupper
  have htoo : A ≤ B * (∫ ω, |u (e ω) - u ω| ∂μ) + ∫ ω, |h (e ω) - g ω| ∂μ :=
    halg.le.trans (abs_integral_le_integral_abs.trans hupper)
  have heq : B * ε + ε = A := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ hpos.ne'
  exact (not_lt_of_ge htoo) ((add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hfix.le hB) hmove).trans_eq heq)

/-- If each centered variable can be swapped relative to the product of the
other factors, the full product has expectation one. The subset quantifier
is needed because one factor is removed at every induction step. -/
theorem integral_prod_eq_one [IsProbabilityMeasure μ] {ι : Type*}
    (P : Finset ι) (u : ι → Ω → ℝ) (M : ι → MeasurableSpace Ω) (c : ℝ)
    (fields : ∀ i ∈ P, M i ≤ m₀)
    (hi : ∀ i ∈ P, Integrable (u i) μ)
    (hb : ∀ i ∈ P, ∀ᵐ ω ∂μ, |u i ω| ≤ 1)
    (hc : ∀ i ∈ P, μ[u i | M i] =ᵐ[μ] 0)
    (swap : ∀ i ∈ P, ∀ Q ⊆ P, i ∉ Q →
      Swappable μ (M i) (u i) (fun ω => ∏ j ∈ Q, (1 + c * u j ω))) :
    (∫ ω, ∏ i ∈ P, (1 + c * u i ω) ∂μ) = 1 := by
  classical
  let F := fun (Q : Finset ι) (ω : Ω) => ∏ i ∈ Q, (1 + c * u i ω)
  suffices ∀ Q ⊆ P, Integrable (F Q) μ ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ, |F Q ω| ≤ B) ∧
      (∫ ω, F Q ω ∂μ) = 1 from (this P (Finset.Subset.refl _)).2.2
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨by simp [F], ⟨1, zero_le_one, by simp [F]⟩, by simp [F]⟩
  | @insert i Q hn ih =>
    intro hs
    have hip := hs (mem_insert_self i Q)
    have hsub := (insert_subset_iff.mp hs).2
    obtain ⟨hF, ⟨B, hB, hbF⟩, hint⟩ := ih hsub
    have hmul := bdd_left (hi i hip) (hb i hip) hF
    have hz := integral_mul_eq_zero (fields i hip) (hi i hip) (hb i hip) (hc i hip)
      hF hB hbF (swap i hip Q hsub hn)
    have eq : F (insert i Q) = F Q + (fun ω => c * ((u i * F Q) ω)) := by
      ext ω
      simp only [F, prod_insert hn, Pi.add_apply, Pi.mul_apply]
      ring
    refine ⟨eq.symm ▸ hF.add (hmul.const_mul c), ?_, ?_⟩
    · refine ⟨(1 + |c|) * B, mul_nonneg (by positivity) hB, ?_⟩
      filter_upwards [hb i hip, hbF] with ω hu hv
      change |∏ j ∈ insert i Q, (1 + c * u j ω)| ≤ _
      rw [prod_insert hn, abs_mul]
      refine mul_le_mul ?_ hv (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hu) _
    · rw [eq]
      simp only [Pi.add_apply]
      rw [integral_add hF (hmul.const_mul c), integral_const_mul, hint]
      change ∫ ω, (u i * F Q) ω ∂μ = 0 at hz
      rw [hz, mul_zero, add_zero]

end UniversalClique.Anchor
