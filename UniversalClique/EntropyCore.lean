module

public import BoundedArity.EntropyMap
public import Mathlib.Tactic.Linarith

/-!
# A finite core for simultaneous compression of discrete observations

Choose a finite set carrying almost all the probability and almost all
the entropy of the original law. Every observation that keeps the fibres
through this set intact loses at most the same small amount of entropy.
The choice of set is uniform in the observations and their alphabets.
-/

@[expose] public section

namespace UniversalClique.Compression

open BoundedArity Filter
open scoped ENNReal

variable {Ω X Y : Type} (μ : PMF Ω)

private theorem observed_term (f : Ω → X) (w : Ω) :
    μ w * pmfSurprisal ((μ.map f) (f w)) ≤ pmfEntropyTerm (μ w) := by
  rw [pmfEntropyTerm_eq_mul_surprisal _ (μ.apply_ne_top w)]
  by_cases hw : μ w = 0
  · simp [hw]
  exact mul_le_mul' le_rfl (pmfSurprisal_antitone hw ((μ.map f).apply_ne_top (f w))
    (pmf_apply_le_map μ f w))

/-- Only the entropy of the atoms outside the core can be lost. -/
theorem entropy_on_core (hμ : pmfEntropy μ ≠ ⊤) (F : Finset Ω)
    (f : Ω → X) (g : Ω → Y)
    (hf : ∀ w ∈ F, ∀ v, g v = g w ↔ f v = f w) :
    pmfEntropyReal (μ.map f) + (∑ w ∈ F, (pmfEntropyTerm (μ w)).toReal) ≤
      pmfEntropyReal (μ.map g) + pmfEntropyReal μ := by
  classical
  let u := fun w => if w ∈ F then pmfEntropyTerm (μ w) else 0
  have hs : ∑' w, u w = ∑ w ∈ F, pmfEntropyTerm (μ w) := by
    rw [tsum_eq_sum (s := F) (fun w hw => by simp [u, hw])]
    exact Finset.sum_congr rfl fun w hw => by simp [u, hw]
  have hm : pmfEntropy (μ.map f) + (∑ w ∈ F, pmfEntropyTerm (μ w)) ≤
      pmfEntropy (μ.map g) + pmfEntropy μ := by
    rw [pmfEntropy_map_eq_weighted_sum, pmfEntropy_map_eq_weighted_sum, ← hs, pmfEntropy,
      ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : w ∈ F
    · have h : (μ.map g) (g w) = (μ.map f) (f w) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun v => ?_
        have he : g w = g v ↔ f w = f v := eq_comm.trans ((hf w hw v).trans eq_comm)
        simp only [he]
      simp [h, u, hw]
    · simp only [u, ite_eq_right hw, add_zero]
      exact (observed_term μ f w).trans le_add_self
  have ht := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨pmfEntropy_map_ne_top μ g hμ, hμ⟩) hm
  rw [ENNReal.toReal_add (pmfEntropy_map_ne_top μ f hμ)
      (ENNReal.sum_ne_top.mpr fun _ _ => pmfEntropyTerm_ne_top _),
    ENNReal.toReal_sum (fun _ _ => pmfEntropyTerm_ne_top _),
    ENNReal.toReal_add (pmfEntropy_map_ne_top μ g hμ) hμ] at ht
  exact ht

theorem core (hμ : pmfEntropy μ ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset Ω, (∑ w ∈ F, (μ w).toReal) ≥ 1 - ε ∧
      ∀ (X Y : Type) (f : Ω → X) (g : Ω → Y),
        (∀ w ∈ F, ∀ v, g v = g w → f v = f w) →
        (∀ v w, f v = f w → g v = g w) →
        pmfEntropyReal (μ.map f) ≤ pmfEntropyReal (μ.map g) + ε := by
  have mass : HasSum (fun w => (μ w).toReal) 1 := by
    have h := (ENNReal.summable_toReal μ.tsum_coe_ne_top).hasSum
    rwa [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one] at h
  have entropy : HasSum (fun w => (pmfEntropyTerm (μ w)).toReal) (pmfEntropyReal μ) := by
    have h := (ENNReal.summable_toReal hμ).hasSum
    rwa [← ENNReal.tsum_toReal_eq (fun w => pmfEntropyTerm_ne_top (μ w))] at h
  have hm : ∀ᶠ F : Finset Ω in atTop, 1 - ε < ∑ w ∈ F, (μ w).toReal :=
    mass.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have he : ∀ᶠ F : Finset Ω in atTop,
      pmfEntropyReal μ - ε < ∑ w ∈ F, (pmfEntropyTerm (μ w)).toReal :=
    entropy.eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨F, hF, hE⟩ := (hm.and he).exists
  refine ⟨F,hF.le,?_⟩
  intro X Y f g hf hg
  have h := entropy_on_core μ hμ F f g (fun w hw v => ⟨hf w hw v, hg v w⟩)
  linarith only [h, hE]

end UniversalClique.Compression
