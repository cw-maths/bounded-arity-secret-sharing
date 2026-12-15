module

public import UniversalClique.ChangeReference
public import UniversalClique.ArrayStability

/-!
# Finite obstruction with an approximate reference

For each sufficiently large number of sites one may choose the reference
tolerance before choosing any alphabets. This allows vertex partitions
to be refined with the number of sites fixed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open RelativeEntropy HistoryChain MergeUpper

/-- A simultaneous change of reference for two branches. -/
theorem change_pair {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hhalf : δ ≤ 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Type) [Fintype X] (μ : Bool → X → ℝ) (p r : X → ℝ),
      (∀ s x, 0 ≤ μ s x) → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ r x) →
      (∀ s x, 0 < μ s x → 0 < p x) → (∀ s, ∑ x, μ s x = 1) →
      (∑ x, p x = 1) → (∑ x, r x = 1) →
      kl (μ false) p + kl (μ true) p ≤ M → tv p r ≤ η →
      ∃ ν : Bool → X → ℝ, (∀ s x, 0 ≤ ν s x) ∧ (∀ s, ∑ x, ν s x = 1) ∧
        (∀ s x, 0 < ν s x → 0 < r x) ∧ (∀ s, tv (ν s) (μ s) ≤ δ) ∧
        kl (ν false) r + kl (ν true) r ≤ 2 * M + 8 := by
  obtain ⟨η,hη,h⟩ := change_reference hM hδ hhalf
  refine ⟨η,hη,?_⟩
  intro X inst μ p r hμ hp hr hd hμ1 hp1 hr1 hkl htv
  have hn (s) := kl_nonneg (hμ s) hp (hd s) (hμ1 s) hp1
  have hc (s) : kl (μ s) p ≤ M := by
    cases s <;> linarith only [hkl, hn false, hn true]
  choose ν hν using fun s => h X (μ s) p r (hμ s) hp hr (hd s) (hμ1 s) hp1 hr1 (hc s) htv
  refine ⟨ν, fun s => (hν s).1, fun s => (hν s).2.1, fun s => (hν s).2.2.1,
    fun s => (hν s).2.2.2.1, ?_⟩
  linarith only [hkl, (hν false).2.2.2.2, (hν true).2.2.2.2]

/-- Uniform over all alphabets, kernels and decoders. The positive
error bound depends only on C. The reference tolerance can also
depend on the number of sites. -/
theorem nearby_obstruction (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ m ≥ M, ∃ η : ℝ, 0 < η ∧
      ∀ (V A L : Type) [Fintype V] [Fintype A] [Fintype L]
        (b : Kernels m V A L) (p : Outcome m V A L → ℝ)
        (μ : Bool → Outcome m V A L → ℝ) (d : Decoder m V A L),
        (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
        (∀ s z, 0 ≤ μ s z) → (∀ s, ∑ z, μ s z = 1) →
        (∀ s z, 0 < μ s z → 0 < p z) →
        kl (μ false) p + kl (μ true) p ≤ C * m →
        tv p b.law ≤ η → (tests d).privacy μ ≤ 1/8 →
        ∃ s, ε < (tests d).error (μ s) s := by
  obtain ⟨ε,hε,M,hM⟩ := finite_obstruction (2 * C + 8) (by positivity)
  let δ := min (1 / 16 : ℝ) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsmall : δ ≤ 1/16 := min_le_left _ _
  have herr : δ ≤ ε/4 := min_le_right _ _
  refine ⟨ε/2, by positivity, M + 1, ?_⟩
  intro m hm
  obtain ⟨η,hη,h⟩ := change_pair (M := C * m) (by positivity) hδ (by linarith only [hsmall])
  refine ⟨η,hη,?_⟩
  intro V A L _ _ _ b p μ d hp hp1 hμ hμ1 hd hkl ht hpriv
  obtain ⟨ν,hν,hν1,hd',ht',hc⟩ :=
    h _ μ p b.law hμ hp b.law_nn hd hμ1 hp1 b.law_sum hkl ht
  have hp' : (tests d).privacy ν ≤ 1 / 4 := by
    linarith only [privacy_le d μ ν ht' hδ.le, hpriv, hsmall]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨s,hs⟩ := hM m (by omega) V A L b ν d hν hν1 hd' (by linarith only [hc,hm']) hp'
  exact ⟨s, by linarith only [hs, herr, error_le d μ ν ht' hδ.le s]⟩

end UniversalClique.ArrayModel
