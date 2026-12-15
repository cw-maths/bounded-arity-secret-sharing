module

public import UniversalClique.ArrayRealizes

/-!
# Finite two-branch obstruction

For every fixed linear information budget, sufficiently large finite
arrays admit no two changes of measure with small average singleton
discrepancy and small average decoding error in both branches. The size
and error thresholds are uniform over the finite alphabets, kernels
and decoders. This is the finite part of Lemma 1.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open RelativeEntropy HistoryChain

/-- A decoder has access to both sites and the one extra pair label. -/
abbrev Decoder (m : ℕ) (V A L : Type) :=
  Fin m → Fin m → Site m V A → Site m V A → L → Bool

/-- The robust finite statement. The information bound uses nats.
The privacy tolerance is an average over sites. Error is averaged
over all ordered distinct pairs under the specified branch. -/
theorem finite_obstruction (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ m ≥ M,
      ∀ (V A L : Type) [Fintype V] [Fintype A] [Fintype L]
        (b : Kernels m V A L) (μ : Bool → Outcome m V A L → ℝ) (d : Decoder m V A L),
        (∀ s z, 0 ≤ μ s z) → (∀ s, ∑ z, μ s z = 1) →
        (∀ s z, 0 < μ s z → 0 < b.law z) →
        kl (μ false) b.law + kl (μ true) b.law ≤ C * m →
        (tests d).privacy μ ≤ 1/4 →
        ∃ s, ε < (tests d).error (μ s) s := by
  obtain ⟨K,ε,hK,hε,R₀,hr,M,hM⟩ := Merge.eventual_exclusion C hC
  refine ⟨ε,hε,M + 6 * R₀,?_⟩
  intro m hm V A L _ _ _ b μ d hμ hn hdom hkl hpriv
  by_contra! herr
  have ref := b.model
  obtain ⟨R,hlo,hhi,he⟩ := Records.estimates ref.toReference b.law_nn μ hμ hdom hn
    b.law_sum C hC hkl hr (by omega)
  have hR : 0 < R := by omega
  have hsize : 2 * R ≤ m := by omega
  have hslot : 3 * R < m := by omega
  have v : ∀ i : Fin m, ∃ _ : V, True := by
    intro i
    by_contra! h
    have hw := b.w_sum i
    have : IsEmpty V := ⟨fun x => h x⟩
    simp at hw
  let v₀ := fun i => (v i).choose
  have h := b.realizes v₀ hsize hR μ hμ hn hdom d
  have hq : ∀ s, Records.Change (μ s) b.law := fun s => ⟨hμ s,hn s,hdom s⟩
  exact (hM (m - 2 * R) (by omega)).2 R hlo hhi
    (h.feasible ref (correctReading d) hq b.law_nn he herr hpriv hR hslot hC (by linarith))

/-- With perfect privacy and decoding the sum of divergences exceeds
every fixed linear bound, uniformly over finite reference arrays. -/
theorem exact_obstruction (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℕ, ∀ m ≥ M,
      ∀ (V A L : Type) [Fintype V] [Fintype A] [Fintype L]
        (b : Kernels m V A L) (μ : Bool → Outcome m V A L → ℝ) (d : Decoder m V A L),
        (∀ s z, 0 ≤ μ s z) → (∀ s, ∑ z, μ s z = 1) →
        (∀ s z, 0 < μ s z → 0 < b.law z) →
        (∀ i, marginal (μ false) (fun z => z.1 i) = marginal (μ true) (fun z => z.1 i)) →
        (∀ s i k, i ≠ k → ∀ z, 0 < μ s z → d i k (z.1 i) (z.1 k) (label i k z) = s) →
        C * m < kl (μ false) b.law + kl (μ true) b.law := by
  obtain ⟨ε,hε,M,hM⟩ := finite_obstruction C hC
  refine ⟨M,?_⟩
  intro m hm V A L _ _ _ b μ d hμ hn hdom hp hd
  by_contra! h
  have hpriv : (tests d).privacy μ ≤ 1/4 := by
    simp [Records.Tests.privacy, tests, hp, MergeUpper.tv]
  obtain ⟨s,hs⟩ := hM m hm V A L b μ d hμ hn hdom h hpriv
  have hz (i k : Fin m) (hik : i ≠ k) : (tests d).loss (μ s) s i k = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases (hμ s z).eq_or_lt with he | he
    · rw [← he,zero_mul]
    · simp [tests,hd s i k hik z he]
  have he : (tests d).error (μ s) s = 0 := by
    unfold Records.Tests.error
    rw [Finset.sum_eq_zero,zero_div]
    intro i _
    refine Finset.sum_eq_zero fun k _ => ?_
    split
    · rfl
    next hk => exact hz i k hk
  exact (hε.trans hs).ne he.symm

end UniversalClique.ArrayModel
