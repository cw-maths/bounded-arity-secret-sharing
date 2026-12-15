module

public import UniversalClique.Anchor
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Projected edges in an exchangeable array

Section 2, equation (11). Duplicate each endpoint in turn. Two conditional
Cauchy–Schwarz estimates reduce a correlation with full endpoint tests
to a four-edge moment. The anchor swap lemma kills this moment using the
smaller field of projected endpoint records.

The inputs below are conditional moment identities for fresh copies and
an approximate relabeling for the other three edges. Establishing them for
the limiting array is a separate step.
-/

@[expose] public section

namespace UniversalClique.ProjectedEdge

open MeasureTheory Filter

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Normalization for a bounded test, including centered indicator tests. -/
def UnitTest (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Integrable f μ ∧ ∀ᵐ ω ∂μ, |f ω| ≤ 1

theorem UnitTest.mul {f g : Ω → ℝ} (hf : UnitTest μ f) (hg : UnitTest μ g) :
    UnitTest μ (f * g) := by
  refine ⟨hg.1.bdd_mul hf.1.aestronglyMeasurable (c := 1) (by simpa using hf.2), ?_⟩
  filter_upwards [hf.2, hg.2] with ω h k
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans h

/-- The two consequences of drawing a conditionally independent copy
needed for a particular tested variable. -/
def FreshCopy (μ : Measure Ω) (m : MeasurableSpace Ω) (f g : Ω → ℝ) : Prop :=
  μ[g | m] =ᵐ[μ] μ[f | m] ∧
  μ[f * g | m] =ᵐ[μ] μ[f | m] * μ[g | m]

variable [IsProbabilityMeasure μ]

/-- Fresh-copy moment identities follow from identical conditional
means and swaps that move the copy into the base field on each base
event. Normalizing the centered test by two keeps it in the unit ball. -/
theorem freshCopy_of_swaps {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hm : m ≤ m₀) (hf : UnitTest μ f) (hg : UnitTest μ g)
    (heq : μ[g | m] =ᵐ[μ] μ[f | m])
    (hswap : ∀ s, MeasurableSet[m] s →
      Anchor.Swappable μ m ((1 / 2 : ℝ) • (f - μ[f | m])) (s.indicator g)) :
    FreshCopy μ m f g := by
  let q := μ[f | m]
  let d := (1 / 2 : ℝ) • (f - q)
  have hq : UnitTest μ q :=
    ⟨integrable_condExp, ae_bdd_abs_condExp_of_ae_bdd_abs hf.2⟩
  have hd : UnitTest μ d := by
    refine ⟨(hf.1.sub hq.1).const_mul (1 / 2), ?_⟩
    filter_upwards [hf.2, hq.2] with ω h k
    change |1 / 2 * (f ω - q ω)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h, abs_le.mp k]
  have hzero : μ[d | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul (μ := μ) (1 / 2 : ℝ) (f - q) m,
      condExp_sub hf.1 hq.1 m, condExp_condExp_of_le (μ := μ) (f := f)
        (le_refl m) hm] with ω h k l
    change μ[(1 / 2 : ℝ) • (f - q) | m] ω = 0
    rw [h, Pi.smul_apply, k, Pi.sub_apply, show μ[q | m] ω = μ[f | m] ω from l,
      sub_self, smul_zero]
  have hfg := (hf.mul hg).1
  have hqg := (hq.mul hg).1
  refine ⟨heq, EventuallyEq.trans ?_ (condExp_mul_of_stronglyMeasurable_left
    stronglyMeasurable_condExp hqg hg.1)⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfg
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  have h₀ := hm s hs
  have hbound : ∀ᵐ ω ∂μ, |s.indicator g ω| ≤ 1 := by
    filter_upwards [hg.2] with ω h
    by_cases hω : ω ∈ s <;> simp [hω, h]
  have hz := Anchor.integral_mul_eq_zero hm hd.1 hd.2 hzero
    (hg.1.indicator h₀) zero_le_one hbound (hswap s hs)
  have ident : (fun ω => d ω * s.indicator g ω) =
      fun ω => (1 / 2 : ℝ) * (s.indicator (f * g) ω - s.indicator (q * g) ω) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω, d]
    ring
  rw [ident, integral_const_mul, integral_sub (hfg.indicator h₀) (hqg.indicator h₀),
    integral_indicator h₀, integral_indicator h₀] at hz
  rw [setIntegral_condExp hm hqg hs]
  linarith only [hz]

/-- Remove an observable unit test and duplicate the other factor. -/
theorem square_le_copy {m : MeasurableSpace Ω} {f g t : Ω → ℝ}
    (hm : m ≤ m₀) (hf : UnitTest μ f) (ht : UnitTest μ t)
    (hvis : AEStronglyMeasurable[m] t μ) (hcopy : FreshCopy μ m f g) :
    (∫ ω, f ω * t ω ∂μ) ^ 2 ≤ ∫ ω, f ω * g ω ∂μ := by
  let q := μ[f | m]
  have hqt : μ[f * t | m] =ᵐ[μ] q * t :=
    condExp_mul_of_aestronglyMeasurable_right hvis (hf.mul ht).1 hf.1
  have hqq : μ[f * g | m] =ᵐ[μ] q * q := by
    filter_upwards [hcopy.1, hcopy.2] with ω h k
    rw [k, Pi.mul_apply, Pi.mul_apply, h]
  have hqt' : Integrable (q * t) μ := integrable_condExp.congr hqt
  have hqq' : Integrable (q * q) μ := integrable_condExp.congr hqq
  change (∫ ω, (f * t) ω ∂μ) ^ 2 ≤ ∫ ω, (f * g) ω ∂μ
  rw [← integral_condExp hm (f := f * t), ← integral_condExp hm (f := f * g),
    integral_congr_ae hqt, integral_congr_ae hqq]
  let b := ∫ ω, (q * t) ω ∂μ
  have hle : (fun ω => (2 * b) * (q * t) ω) ≤ᵐ[μ] fun ω => (q * q) ω + b ^ 2 := by
    filter_upwards [ht.2] with ω h
    have hsq : (t ω)^2 ≤ 1 := by
      have h' := abs_le.mp h
      nlinarith [h'.1, h'.2]
    simp only [Pi.mul_apply]
    nlinarith only [sq_nonneg (q ω - b * t ω),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]
  have h := integral_mono_ae (hqt'.const_mul (2 * b))
    (hqq'.add (integrable_const (b ^ 2))) hle
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hqq' (integrable_const (b ^ 2))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold b at h
  nlinarith only [h]

/-- Four copies of the centered edge test on (i,j), (i',j), (i,j')
and (i',j') are denoted by r, s, p and q respectively. The test v of j
is visible in the first conditioning field. Both tests u and u' of the
two row endpoints are visible in the second field. -/
theorem fourth_le_edges {a b : MeasurableSpace Ω}
    {r s p q u u' v : Ω → ℝ}
    (ha : a ≤ m₀) (hb : b ≤ m₀)
    (hr : UnitTest μ r) (hs : UnitTest μ s)
    (hu : UnitTest μ u) (hu' : UnitTest μ u') (hv : UnitTest μ v)
    (hvis : AEStronglyMeasurable[a] v μ)
    (hvis' : AEStronglyMeasurable[b] (u * u') μ)
    (hi : FreshCopy μ a (r * u) (s * u'))
    (hj : FreshCopy μ b (r * s) (p * q)) :
    (∫ ω, r ω * u ω * v ω ∂μ) ^ 4 ≤
      ∫ ω, r ω * (s ω * (p ω * q ω)) ∂μ := by
  have first := square_le_copy ha (hr.mul hu) hv hvis hi
  have second := square_le_copy hb (hr.mul hs) (hu.mul hu') hvis' hj
  simp only [Pi.mul_apply] at first second
  simp_rw [mul_mul_mul_comm (r _) (u _) (s _) (u' _)] at first
  simp_rw [mul_assoc (r _) (s _) (p _ * q _)] at second
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) first 2).trans second

/-- The projected-edge correlation vanishes. Here m is the field of the
base and the two projected records. Only the other three edges have to
move into m under a swap. Neither full endpoint test need be m-measurable. -/
theorem projected_edge_zero {a b m : MeasurableSpace Ω}
    {r s p q u u' v : Ω → ℝ}
    (ha : a ≤ m₀) (hb : b ≤ m₀) (hm : m ≤ m₀)
    (hr : UnitTest μ r) (hs : UnitTest μ s)
    (hp : UnitTest μ p) (hq : UnitTest μ q)
    (hu : UnitTest μ u) (hu' : UnitTest μ u') (hv : UnitTest μ v)
    (hvis : AEStronglyMeasurable[a] v μ)
    (hvis' : AEStronglyMeasurable[b] (u * u') μ)
    (hi : FreshCopy μ a (r * u) (s * u'))
    (hj : FreshCopy μ b (r * s) (p * q))
    (hcenter : μ[r | m] =ᵐ[μ] 0)
    (hswap : Anchor.Swappable μ m r (s * (p * q))) :
    (∫ ω, r ω * u ω * v ω ∂μ) = 0 := by
  have h := fourth_le_edges ha hb hr hs hu hu' hv hvis hvis' hi hj
  have hother := hs.mul (hp.mul hq)
  have hz := Anchor.integral_mul_eq_zero hm hr.1 hr.2 hcenter hother.1
    zero_le_one hother.2 hswap
  simp only [Pi.mul_apply] at hz
  rw [hz] at h
  by_contra hne
  exact (not_lt_of_ge h) (by positivity)

end UniversalClique.ProjectedEdge
