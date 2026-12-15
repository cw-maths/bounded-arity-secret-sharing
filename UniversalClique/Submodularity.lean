module

public import UniversalClique.FiniteEntropy
public import UniversalClique.Setup

/-!
# Conditional mutual information for countable observations

The conditional product law uses mass p(x,z) p(y,z)/p(z), which vanishes
at null z. Nonnegative sums give the extended-entropy inequality before
any finiteness assumption is used.
-/

@[expose] public section

namespace UniversalClique

open scoped ENNReal
open BoundedArity

private noncomputable def conversion : ℝ≥0∞ := ENNReal.ofReal (1 / Real.log 2)

private theorem surprise_real (a : ℝ≥0∞) (ha : a ≤ 1) :
    (pmfSurprisal a).toReal = -Real.log a.toReal / Real.log 2 := by
  unfold pmfSurprisal
  apply ENNReal.toReal_ofReal
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha))) log_two_pos.le

private theorem cond_atom {p a b c : ℝ≥0∞} (hpa : p ≤ a) (hpb : p ≤ b) (hpc : p ≤ c)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (pmfEntropyTerm p + p * pmfSurprisal c) + p * conversion ≤
      (p * pmfSurprisal a + p * pmfSurprisal b) + a * b / c * conversion := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hat := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hbt := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hct := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have hpt := ne_top_of_le_ne_top hat hpa
  have hnt : conversion ≠ ⊤ := ENNReal.ofReal_ne_top
  have hst (x : ℝ≥0∞) : pmfSurprisal x ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have ha' := hp.trans_le (ENNReal.toReal_mono hat hpa)
  have hb' := hp.trans_le (ENNReal.toReal_mono hbt hpb)
  have hc' := hp.trans_le (ENNReal.toReal_mono hct hpc)
  have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos ha' hb') hc') hp)
  rw [Real.log_div (div_pos (mul_pos ha' hb') hc').ne' hp.ne',
      Real.log_div (mul_pos ha' hb').ne' hc'.ne', Real.log_mul ha'.ne' hb'.ne'] at hlog
  have hineq := mul_le_mul_of_nonneg_right hlog hp.le
  rw [sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hineq
  have hqt := ENNReal.div_ne_top (ENNReal.mul_ne_top hat hbt) (ne_of_gt ((pos_of_ne_zero hp0).trans_le hpc))
  rw [pmfEntropyTerm_eq_mul_surprisal p hpt]
  have h1 := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hpt (hst p), ENNReal.mul_ne_top hpt (hst c)⟩
  have h2 := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hpt (hst a), ENNReal.mul_ne_top hpt (hst b)⟩
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.mul_ne_top hpt hnt⟩)
    (ENNReal.add_ne_top.mpr ⟨h2, ENNReal.mul_ne_top hqt hnt⟩)).mp
  rw [ENNReal.toReal_add h1 (ENNReal.mul_ne_top hpt hnt),
    ENNReal.toReal_add h2 (ENNReal.mul_ne_top hqt hnt),
    ENNReal.toReal_add (ENNReal.mul_ne_top hpt (hst p)) (ENNReal.mul_ne_top hpt (hst c)),
    ENNReal.toReal_add (ENNReal.mul_ne_top hpt (hst a)) (ENNReal.mul_ne_top hpt (hst b))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, surprise_real p (hpa.trans ha),
    surprise_real a ha, surprise_real b hb, surprise_real c hc,
    show conversion.toReal = 1 / Real.log 2 from
      ENNReal.toReal_ofReal (div_nonneg zero_le_one log_two_pos.le)]
  have := log_two_pos
  field_simp [hpt] at hineq ⊢
  linarith

private theorem marginal_sum_right {X Z : Type} (p : PMF (X × Z)) (z : Z) :
    (∑' x, p (x,z)) = p.map Prod.snd z := by
  classical
  rw [PMF.map_apply, tsum_prod (f := fun x w => if z = w then p (x,w) else 0)]
  simp

private theorem product_sum {X Y Z : Type} (a : PMF (X × Z)) (b : PMF (Y × Z))
    (c : PMF Z) (ha : a.map Prod.snd = c) (hb : b.map Prod.snd = c) :
    (∑' w : X × Y × Z, a (w.1, w.2.2) * b w.2 / c w.2.2) = 1 := by
  rw [tsum_prod (f := fun x yz => a (x,yz.2) * b yz / c yz.2), tsum_comm]
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, marginal_sum_right, ha]
  rw [tsum_prod (f := fun y z => c z * b (y,z) * (c z)⁻¹), tsum_comm]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, marginal_sum_right, hb]
  rw [← c.tsum_coe]
  refine tsum_congr fun z => ?_
  by_cases h : c z = 0
  · simp [h]
  · rw [mul_assoc, ENNReal.mul_inv_cancel h (c.apply_ne_top z), mul_one]

/-- Strong subadditivity before converting to real numbers. This allows
infinite entropy, avoiding any subtraction of two infinities. -/
theorem triple_submodular {X Y Z : Type} (p : PMF (X × Y × Z)) :
    pmfEntropy p + pmfEntropy (p.map (fun w => w.2.2)) ≤
    pmfEntropy (p.map (fun w => (w.1,w.2.2))) + pmfEntropy (p.map Prod.snd) := by
  have hprod := product_sum (p.map (fun w => (w.1,w.2.2))) (p.map Prod.snd)
    (p.map (fun w => w.2.2)) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl)
  have h := tsum_le_tsum fun w : X × Y × Z =>
    cond_atom (pmf_apply_le_map p (fun u => (u.1,u.2.2)) w) (pmf_apply_le_map p Prod.snd w)
      (pmf_apply_le_map p (fun u => u.2.2) w)
      ((p.map (fun u => (u.1,u.2.2))).coe_le_one (w.1,w.2.2))
      ((p.map Prod.snd).coe_le_one w.2) ((p.map (fun u => u.2.2)).coe_le_one w.2.2)
  simp only [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, hprod, one_mul] at h
  simp only [pmfEntropy_map_eq_weighted_sum]
  exact (ENNReal.add_le_add_iff_right (show conversion ≠ ⊤ from ENNReal.ofReal_ne_top)).mp h

/-- Conditional mutual information is nonnegative for countable
finite-entropy experiments, with arbitrary observations. -/
theorem nonneg_cmi {Ω X Y Z : Type} (μ : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (hμ : pmfEntropy μ ≠ ⊤) : 0 ≤ cmi μ x y z := by
  have h := triple_submodular (μ.map (fun w => (x w, y w, z w)))
  simp only [PMF.map_comp, Function.comp_def] at h
  have hfin (f : Ω → X × Z) (g : Ω → Y × Z) :
      pmfEntropy (μ.map f) + pmfEntropy (μ.map g) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨pmfEntropy_map_ne_top _ _ hμ, pmfEntropy_map_ne_top _ _ hμ⟩
  have hr := ENNReal.toReal_mono (hfin _ _) h
  rw [ENNReal.toReal_add (pmfEntropy_map_ne_top _ _ hμ) (pmfEntropy_map_ne_top _ _ hμ),
      ENNReal.toReal_add (pmfEntropy_map_ne_top _ _ hμ) (pmfEntropy_map_ne_top _ _ hμ)] at hr
  unfold cmi pmfEntropyReal
  linarith

end UniversalClique
