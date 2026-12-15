module

public import UniversalClique.Scheme

/-!
# Eliminating unused dealer randomness

Subadditivity is proved directly for extended entropy of arbitrary PMFs.
A finite sum of individual share entropies then gives a realization on
a space of finite entropy by retaining the joint tuple of secret and shares.
-/

@[expose] public section

namespace UniversalClique

open scoped ENNReal
open BoundedArity

private noncomputable def natToBit : ℝ≥0∞ := ENNReal.ofReal (1 / Real.log 2)

private theorem surprisal_toReal (a : ℝ≥0∞) (ha : a ≤ 1) :
    (pmfSurprisal a).toReal = -Real.log a.toReal / Real.log 2 := by
  unfold pmfSurprisal
  apply ENNReal.toReal_ofReal
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha))) log_two_pos.le

/-- The log inequality at one atom of the joint law. The additive
correction terms sum to the same constant on the two sides. -/
private theorem gibbs_atom {p a b : ℝ≥0∞} (hpa : p ≤ a) (hpb : p ≤ b)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    pmfEntropyTerm p + p * natToBit ≤
      (p * pmfSurprisal a + p * pmfSurprisal b) + a * b * natToBit := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hat := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hbt := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hpt := ne_top_of_le_ne_top hat hpa
  have hct : natToBit ≠ ⊤ := ENNReal.ofReal_ne_top
  have hst (x : ℝ≥0∞) : pmfSurprisal x ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have ha' := hp.trans_le (ENNReal.toReal_mono hat hpa)
  have hb' := hp.trans_le (ENNReal.toReal_mono hbt hpb)
  have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha' hb') hp)
  rw [Real.log_div (mul_pos ha' hb').ne' hp.ne', Real.log_mul ha'.ne' hb'.ne'] at hlog
  have hineq := mul_le_mul_of_nonneg_right hlog hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hineq
  rw [pmfEntropyTerm_eq_mul_surprisal p hpt]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hpt (hst _), ENNReal.mul_ne_top hpt hct⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hpt (hst _), ENNReal.mul_ne_top hpt (hst _)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hat hbt) hct⟩)).mp
  simp only [ENNReal.toReal_add (ENNReal.mul_ne_top hpt (hst _)) (ENNReal.mul_ne_top hpt hct),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hpt (hst a), ENNReal.mul_ne_top hpt (hst b)⟩)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat hbt) hct),
    ENNReal.toReal_add (ENNReal.mul_ne_top hpt (hst a)) (ENNReal.mul_ne_top hpt (hst b)),
    ENNReal.toReal_mul, surprisal_toReal p (hpa.trans ha), surprisal_toReal a ha,
    surprisal_toReal b hb, show natToBit.toReal = 1 / Real.log 2 from
      ENNReal.toReal_ofReal (div_nonneg zero_le_one log_two_pos.le)]
  have := log_two_pos
  field_simp
  linarith

/-- Discrete subadditivity, without a finite-alphabet or finite-entropy hypothesis. -/
theorem pair_subadditive {α β : Type*} (p : PMF (α × β)) :
    pmfEntropy p ≤ pmfEntropy (p.map Prod.fst) + pmfEntropy (p.map Prod.snd) := by
  have hprod : (∑' x : α × β, (p.map Prod.fst) x.1 * (p.map Prod.snd) x.2) = 1 := by
    rw [tsum_prod (f := fun x y => (p.map Prod.fst) x * (p.map Prod.snd) y)]
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have h := tsum_le_tsum fun x : α × β =>
    gibbs_atom (pmf_apply_le_map p Prod.fst x) (pmf_apply_le_map p Prod.snd x)
      ((p.map Prod.fst).coe_le_one x.1) ((p.map Prod.snd).coe_le_one x.2)
  simp only [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, hprod, one_mul] at h
  rw [pmfEntropy_map_eq_weighted_sum, pmfEntropy_map_eq_weighted_sum]
  exact (ENNReal.add_le_add_iff_right (show natToBit ≠ ⊤ from ENNReal.ofReal_ne_top)).mp h

theorem joint_subadditive {Ω α β : Type*} (μ : PMF Ω) (f : Ω → α) (g : Ω → β) :
    pmfEntropy (μ.map (fun w => (f w, g w))) ≤ pmfEntropy (μ.map f) + pmfEntropy (μ.map g) := by
  have h := pair_subadditive (μ.map (fun w => (f w, g w)))
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h


namespace Deal

variable {P : Type} (d : Deal P)

/-- Entropy of the entire observed tuple is bounded by the sum of share costs. -/
theorem view_le_sum (A : Finset P) :
    pmfEntropy (d.μ.map (d.view A)) ≤ ∑ i ∈ A, d.cost i := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, pmfEntropy_subsingleton]
  | @insert i A hi ih =>
    let rejoin : d.Alphabet i × (∀ j : A, d.Alphabet j.val) →
        (∀ j : (insert i A : Finset P), d.Alphabet j.val) := by
      intro x j
      by_cases h : j.val = i
      · exact h.symm ▸ x.1
      · exact x.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
    have he : rejoin ∘ (fun w => (d.share i w, d.view A w)) = d.view (insert i A) := by
      funext w j
      rcases j with ⟨j, hj⟩
      by_cases h : j = i
      · subst j
        simp [rejoin, view]
      · simp [rejoin, view, h]
    have hj := pmfEntropy_map_le (d.μ.map (fun w => (d.share i w, d.view A w))) rejoin
    rw [PMF.map_comp, he] at hj
    rw [Finset.sum_insert hi]
    exact hj.trans ((joint_subadditive d.μ (d.share i) (d.view A)).trans
      (add_le_add le_rfl ih))

variable [Fintype P]

/-- The joint value of the secret and the shares. -/
def record (w : d.Ω) : Bool × (∀ i : (Finset.univ : Finset P), d.Alphabet i.val) :=
  (d.secret w, d.view Finset.univ w)

/-- Retain only the secret and the shares, dropping any unused randomness. -/
noncomputable def canonical : Deal P where
  Ω := Bool × (∀ i : (Finset.univ : Finset P), d.Alphabet i.val)
  countableΩ := by
    let : ∀ i : (Finset.univ : Finset P), Countable (d.Alphabet i.val) :=
      fun i => d.countableAlphabet i.val
    infer_instance
  μ := d.μ.map d.record
  secret := Prod.fst
  fair := by
    intro b
    rw [PMF.map_comp]
    exact d.fair b
  Alphabet := d.Alphabet
  countableAlphabet := d.countableAlphabet
  share := fun i x => x.2 ⟨i, Finset.mem_univ i⟩

theorem canonical_cost (i : P) : d.canonical.cost i = d.cost i := by
  unfold cost
  change pmfEntropy ((d.μ.map d.record).map _) = _
  erw [PMF.map_comp]
  rfl

theorem canonical_total : d.canonical.total = d.total :=
  Finset.sum_congr rfl (fun i _ => d.canonical_cost i)

theorem canonical_perfect {auth : Finset P → Prop} (h : d.Perfect auth) :
    d.canonical.Perfect auth := by
  constructor
  · intro A hA
    obtain ⟨decode, hd⟩ := h.1 A hA
    refine ⟨decode, ?_⟩
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff d.record d.μ w).mp hw
    exact hd x hx
  · intro A hA test
    change (d.μ.map d.record).map _ (false, true) = (d.μ.map d.record).map _ (true, true)
    erw [PMF.map_comp]
    exact h.2 A hA test

/-- The underlying law may have infinite entropy even for a scheme of
finite cost. Its canonical realization has finite entropy whenever each
physical share does. -/
theorem canonical_finite (h : d.total ≠ ⊤) : pmfEntropy d.canonical.μ ≠ ⊤ := by
  have hfin : pmfEntropy (d.μ.map (d.view Finset.univ)) ≠ ⊤ :=
    ne_top_of_le_ne_top h (d.view_le_sum Finset.univ)
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨pmfEntropy_ne_top (d.μ.map d.secret), hfin⟩)
    (joint_subadditive d.μ d.secret (d.view Finset.univ))

end Deal

end UniversalClique
