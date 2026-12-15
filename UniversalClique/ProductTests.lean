module

public import UniversalClique.Packing
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A product-test route to likelihood measurability

This bypasses the general conditional KL tensorization in (6). A bounded
conditioned residual has integral zero. If it has positive correlation δ
with the target likelihood, we use its copies on a packing to form one
product test. A unit expectation for each product and a quadratic entropy
budget are incompatible with positive δ. The product expectation and
projection onto the target test are explicit hypotheses.
-/

@[expose] public section

namespace UniversalClique.ProductTests

open MeasureTheory Filter Finset

private theorem log_factor {c u : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hu : |u| ≤ 1) :
    0 < 1 + c*u ∧ c*u - 2*c^2 ≤ Real.log (1 + c*u) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have h1 : 1/2 ≤ 1 + c*u := by nlinarith
  have hp : 0 < 1 + c*u := by linarith
  refine ⟨hp, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)⟩
  have hs : (c*u)^2 ≤ c^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hh : (c*u)^2 ≤ 2*c^2*(1+c*u) :=
    hs.trans (by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h1)])
  field_simp
  nlinarith

private theorem variational {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y ≤ x * Real.log x - x + y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa using hy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub x (y/x) 1, mul_div_cancel₀ y h.ne'] at hh
  linarith

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A product of positive factors of expectation one as a whole tests
the likelihood L. No independence hypothesis is used beyond that one
joint moment identity. -/
theorem product_test_bound {ι : Type*} (S : Finset ι) (L : Ω → ℝ) (u : ι → Ω → ℝ)
    {c δ : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (hL : Integrable L μ) (h0 : 0 ≤ᵐ[μ] L) (h1 : (∫ ω, L ω ∂μ) = 1)
    (hlog : Integrable (fun ω => L ω * Real.log (L ω)) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ i ∈ S, |u i ω| ≤ 1)
    (hu : ∀ i ∈ S, Integrable (fun ω => L ω * u i ω) μ)
    (hδ : ∀ i ∈ S, (∫ ω, L ω * u i ω ∂μ) = δ)
    (hprod : (∫ ω, ∏ i ∈ S, (1 + c * u i ω) ∂μ) = 1) :
    (S.card : ℝ) * (c * δ - 2*c^2) ≤ ∫ ω, L ω * Real.log (L ω) ∂μ := by
  let Y (ω : Ω) := ∏ i ∈ S, (1 + c * u i ω)
  have hY : Integrable Y μ := by
    by_contra hh
    exact zero_ne_one ((integral_undef hh).symm.trans hprod)
  let f (i : ι) (ω : Ω) := c * (L ω * u i ω) - 2*c^2 * L ω
  have hf (i : ι) (hi : i ∈ S) : Integrable (f i) μ :=
    ((hu i hi).const_mul c).sub (hL.const_mul _)
  have hle : (fun ω => ∑ i ∈ S, f i ω) ≤ᵐ[μ]
      (fun ω => L ω * Real.log (L ω) - L ω + Y ω) := by
    filter_upwards [h0, hb] with ω hx hω
    have hp (i : ι) (hi : i ∈ S) := (log_factor hc hc' (hω i hi)).1
    apply le_trans _ (variational (x := L ω) (y := Y ω) hx (prod_pos hp))
    unfold Y
    rw [Real.log_prod (fun i hi => (hp i hi).ne'), Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    exact le_trans (le_of_eq (show f i ω = L ω * (c * u i ω - 2*c^2) by unfold f; ring))
      (mul_le_mul_of_nonneg_left (log_factor hc hc' (hω i hi)).2 hx)
  have h := integral_mono_ae (integrable_finsetSum S hf) ((hlog.sub hL).add hY) hle
  have hsum : (∫ ω, ∑ i ∈ S, f i ω ∂μ) = (S.card : ℝ) * (c * δ - 2*c^2) := by
    rw [integral_finsetSum S hf]
    calc
      _ = ∑ _i ∈ S, (c * δ - 2*c^2) := by
        refine sum_congr rfl fun i hi => ?_
        unfold f
        rw [integral_sub ((hu i hi).const_mul c) (hL.const_mul _),
          integral_const_mul, integral_const_mul, hδ i hi, h1, mul_one]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  simp only [Pi.add_apply] at h
  rw [hsum, integral_add (hlog.sub hL) hY] at h
  simp only [Pi.sub_apply, integral_sub hlog hL, h1, Y, hprod, sub_add_cancel] at h
  exact h


/-- Bounded block tests with one common moment δ under each tilted law,
a unit product expectation for every packing, and a quadratic KL budget.
These are obligations on the product experiment, not on the physical dealer. -/
def PackableMoment (μ : Measure Ω) (t : ℕ) (C δ : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Finset (Finset (Fin n))), Packing.IsPacking t P →
    ∃ (L : Ω → ℝ) (u : Finset (Fin n) → Ω → ℝ),
      Integrable L μ ∧ 0 ≤ᵐ[μ] L ∧ (∫ ω, L ω ∂μ) = 1 ∧
      Integrable (fun ω => L ω * Real.log (L ω)) μ ∧
      (∫ ω, L ω * Real.log (L ω) ∂μ) ≤ C * (n : ℝ)^2 ∧
      (∀ᵐ ω ∂μ, ∀ U ∈ P, |u U ω| ≤ 1) ∧
      (∀ U ∈ P, Integrable (fun ω => L ω * u U ω) μ) ∧
      (∀ U ∈ P, (∫ ω, L ω * u U ω ∂μ) = δ) ∧
      ∀ c : ℝ, 0 < c → c ≤ 1/2 → (∫ ω, ∏ U ∈ P, (1 + c * u U ω) ∂μ) = 1

theorem moment_nonpos {t : ℕ} (ht : 3 ≤ t) {C δ : ℝ}
    (hpack : PackableMoment μ t C δ) : δ ≤ 0 := by
  by_contra! hδ
  let c := min (1/2 : ℝ) (δ/4)
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  have hc' : c ≤ 1/2 := min_le_left _ _
  have hc'' : c ≤ δ/4 := min_le_right _ _
  have hpos : 0 < c * δ - 2*c^2 := by
    nlinarith [mul_pos hc (show 0 < δ - 2*c by linarith)]
  apply hpos.ne'
  apply Packing.zero_of_quadratic_budget (C := C) ht hpos.le
  intro n P hP
  obtain ⟨L, u, hL, h0, h1, hlog, hcost, hb, hu, hmom, hprod⟩ := hpack n P hP
  exact (product_test_bound P L u hc hc' hL h0 h1 hlog hb hu hmom (hprod c hc hc')).trans hcost

variable [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- The centered indicator of the region where a likelihood exceeds its projection. -/
noncomputable def residual (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : Ω → ℝ :=
  let W := {ω | μ[X | m] ω < X ω}.indicator (fun _ => (1 : ℝ))
  W - μ[W | m]

private theorem signed_indicator (hX : Integrable X μ) :
    Integrable ({ω | μ[X | m] ω < X ω}.indicator (fun _ => (1 : ℝ))) μ ∧
    ∀ ω, {ω | μ[X | m] ω < X ω}.indicator (fun _ => (1 : ℝ)) ω ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · have hY : Integrable μ[X | m] μ := integrable_condExp
    exact (integrable_const _).indicator₀ (nullMeasurableSet_lt hY.aemeasurable hX.aemeasurable)
  · intro ω
    classical
    rw [Set.indicator_apply]
    split <;> simp

private theorem projection_bounds (hm : m ≤ m₀) {W : Ω → ℝ} (hi : Integrable W μ)
    (hb : ∀ ω, W ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, μ[W | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  have lo : 0 ≤ᵐ[μ] W := Eventually.of_forall fun ω => (hb ω).1
  have up : W ≤ᵐ[μ] (fun _ => (1 : ℝ)) := Eventually.of_forall fun ω => (hb ω).2
  have high := condExp_mono (m := m) hi (integrable_const _) up
  rw [condExp_const hm] at high
  filter_upwards [condExp_nonneg (m := m) lo, high] with ω hl hu using ⟨hl, hu⟩

theorem residual_bounds (hm : m ≤ m₀) (hX : Integrable X μ) :
    (∀ᵐ ω ∂μ, |residual μ m X ω| ≤ 1) ∧ μ[residual μ m X | m] =ᵐ[μ] 0 := by
  let W := {ω | μ[X | m] ω < X ω}.indicator (fun _ => (1 : ℝ))
  obtain ⟨hw, hw0⟩ := signed_indicator (m := m) hX
  have hi : Integrable μ[W | m] μ := integrable_condExp
  constructor
  · filter_upwards [projection_bounds hm hw hw0] with ω hω
    change |W ω - μ[W | m] ω| ≤ 1
    have h : W ω ∈ Set.Icc (0 : ℝ) 1 := hw0 ω
    change μ[W | m] ω ∈ Set.Icc (0 : ℝ) 1 at hω
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hω.1, hω.2]
  · filter_upwards [condExp_sub hw hi m, condExp_condExp_of_le
      (μ := μ) (f := W) (le_refl m) hm] with ω hs he
    change μ[W - μ[W | m] | m] ω = 0
    rw [hs, Pi.sub_apply, he, sub_self]

/-- Pairing X with its centered test integrates the positive part of the
difference between X and its projection. A nonpositive moment is only possible
when the difference vanishes almost everywhere. -/
theorem ae_eq_condExp_of_moment_nonpos (hm : m ≤ m₀) (hX : Integrable X μ)
    (h : (∫ ω, X ω * residual μ m X ω ∂μ) ≤ 0) :
    X =ᵐ[μ] μ[X | m] := by
  let Y := μ[X | m]
  let W := {ω | Y ω < X ω}.indicator (fun _ => (1 : ℝ))
  let V := μ[W | m]
  have hi : Integrable Y μ := integrable_condExp
  have hv : Integrable V μ := integrable_condExp
  have hw : Integrable W μ := (signed_indicator (m := m) hX).1
  have hb : ∀ ω, W ω ∈ Set.Icc (0 : ℝ) 1 := (signed_indicator (m := m) hX).2
  have hbW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ (1 : ℝ) := by
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2
  have hbV : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ (1 : ℝ) := by
    filter_upwards [projection_bounds hm hw hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hXW : Integrable (X * W) μ := hX.mul_bdd hw.aestronglyMeasurable hbW
  have hXV : Integrable (X * V) μ := hX.mul_bdd hv.aestronglyMeasurable hbV
  have hYW : Integrable (Y * W) μ := hi.mul_bdd hw.aestronglyMeasurable hbW
  have same : (∫ ω, (X * V) ω ∂μ) = ∫ ω, (Y * W) ω ∂μ := by
    calc
      _ = ∫ ω, μ[X * V | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (Y * V) ω ∂μ := integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hXV hX)
      _ = ∫ ω, μ[Y * W | m] ω ∂μ := integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hYW hw).symm
      _ = _ := integral_condExp hm
  have hle : Y * W ≤ᵐ[μ] X * W := by
    filter_upwards with ω
    simp only [Pi.mul_apply, W, Set.indicator_apply, Set.mem_ofPred_eq]
    split
    · simp only [mul_one]
      exact le_of_lt (by assumption)
    · simp
  have hrev : (∫ ω, (X * W) ω ∂μ) ≤ ∫ ω, (Y * W) ω ∂μ := by
    change (∫ ω, X ω * (W ω - V ω) ∂μ) ≤ 0 at h
    simp only [mul_sub] at h
    rw [← same, ← sub_nonpos, ← integral_sub hXW hXV]
    exact h
  have eq := (integral_eq_iff_of_ae_le hYW hXW hle).mp
    (le_antisymm (integral_mono_ae hYW hXW hle) hrev)
  have hXY : X ≤ᵐ[μ] Y := by
    filter_upwards [eq] with ω hω
    by_contra! hlt
    have one : W ω = 1 := Set.indicator_of_mem (show ω ∈ {z | Y z < X z} from hlt) _
    rw [Pi.mul_apply, Pi.mul_apply, one, mul_one, mul_one] at hω
    exact hlt.ne hω
  exact (integral_eq_iff_of_ae_le hX hi hXY).mp (integral_condExp hm).symm

/-- Product tests suffice to force a measurable version of the target score.
No relative entropy of a conditional distribution is needed in this step. -/
theorem measurable_of_product_tests {t : ℕ} (ht : 3 ≤ t) {C : ℝ}
    (hm : m ≤ m₀) (hX : Integrable X μ)
    (hpack : PackableMoment μ t C (∫ ω, X ω * residual μ m X ω ∂μ)) :
    AEStronglyMeasurable[m] X μ :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr
    (ae_eq_condExp_of_moment_nonpos hm hX (moment_nonpos ht hpack)).symm

end UniversalClique.ProductTests
