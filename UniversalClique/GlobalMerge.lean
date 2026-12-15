module

public import UniversalClique.GlobalMean
public import UniversalClique.GlobalSingleton
public import UniversalClique.LocalExclusion

/-!
# Constructing the merged experiment from global probability bounds

It is enough to identify the reference kernels at the chosen length
and permutation. The branch laws and all numerical bounds are obtained
from the original global observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.Plan

open Merge

variable {J I Y V L Z A B U W D : Type}
  [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U] [Fintype W]
  [Fintype D] [Fintype I] [DecidableEq I] (b : Plan J I Y V L Z A B U W)
  (d : Draw J I Z → U × U → W × W → Bool)

theorem weighted₀ (r : Raw J A I (Site Y U W) D) (K : ℝ) :
    (b.test₀ d).weighted r K b.density₀ = b.error₀ r K d := by
  rw [error₀_eq, BranchTest.weighted, testMass_mean _ _ ((b.test₀ d).term r K b.density₀)]
  have eq (a : Bool) (x : ℝ) : (if a = false then 0 else x) = (if a then x else 0) := by
    cases a <;> rfl
  simp only [failedTest₀, failure₀, eq]
  rfl

theorem weighted₁ (r : Raw J B I (Site Y U W) D) (K : ℝ) :
    (b.test₁ d).weighted r K b.density₁ = b.error₁ r K d := by
  rw [error₁_eq, BranchTest.weighted, testMass_mean _ _ ((b.test₁ d).term r K b.density₁)]
  have eq (a : Bool) (x : ℝ) : (if a = true then 0 else x) = (if !a then x else 0) := by
    cases a <;> rfl
  simp only [failedTest₁, failure₁, eq]
  rfl

end UniversalClique.Disjoint.Plan

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy PartitionSampling PartitionSampling.Template Merge
open _root_.UniversalClique.Disjoint _root_.UniversalClique.Disjoint.Sources

variable {m R : ℕ} {Ω H W V A L Y P T F G B : Type}
  [Fintype Ω] [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L] [Fintype Y]
  [Fintype P] [Fintype T] [Fintype F] [DecidableEq F] [Fintype G] [Fintype B]
  (r : Records m Ω H W V A L) (d : Tests m Ω W L Y) (μ : Bool → Ω → ℝ) (p : Ω → ℝ)
  (hm : 2 * R ≤ m) (o : Reading m R W Y (Observed (Slots m R) V A F B))
  (b : Sources (Context m R) (Slots m R) V A P H T F G B)
  (l : Decoder (Context m R) (Slots m R) V A P F B)

/-- A common representation of the two conditional reference laws.
Only the history marginals use the secret branches. -/
structure Realizes : Prop where
  zero : Fits r d (μ false) p hm false o (b.plan.test₀ l)
  one : Fits r d (μ true) p hm true o (b.plan.test₁ l)
  ref₀ : b.first.Reference (r.slotHist p hm false)
  ref₁ : b.second.Reference (r.slotHist p hm true)

variable {r d μ p hm o b l} {C K ε : ℝ}

theorem Realizes.feasible (h : Realizes r d μ p hm o b l) (ref : r.Model p)
    (hd : d.CorrectReading r) (hq : ∀ s, Change (μ s) p) (hp : ∀ z, 0 ≤ p z)
    (he : ∀ s, r.Estimates (μ s) p C R) (herr : ∀ s, d.error (μ s) s ≤ ε)
    (hpriv : d.privacy μ ≤ 1/4) (hr : 0 < R) (hm' : 3 * R < m)
    (hC : 0 ≤ C) (hK : 0 ≤ K) : Feasible C K ε R (m - 2 * R) := by
  have hn : 2 ≤ m - 2 * R := by omega
  have hrn : R < m - 2 * R := by omega
  have hn' : 1 < (Fintype.card (Slots m R) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 1 < m - 2 * R from hn)
  let a := b.plan
  let x := raw r (μ false) p hm false o (a.test₀ l)
  let y := raw r (μ true) p hm true o (a.test₁ l)
  have v₀ : Increments x a.single₀ := (a.test₀ l).fromRecords_valid r (μ false) p
    (selected hm false) site o.obs o.onto (hq false).nn hp (hq false).dom hn' h.zero.single
  have v₁ : Increments y a.single₁ := (a.test₁ l).fromRecords_valid r (μ true) p
    (selected hm true) site o.obs o.onto (hq true).nn hp (hq true).dom hn' h.one.single
  have v : (a.experiment x y K).Valid K := Plan.valid v₀ v₁ hK
  have htv := h.zero.privacy h.one hq hr hpriv K a.density₀ a.density₁
  rw [← h.zero.outer] at htv
  have e₀ := h.zero.weighted ref hd (hq false) hp (he false) (herr false) hr hn hrn hC hK a.density₀
  have e₁ := h.one.weighted ref hd (hq true) hp (he true) (herr true) hr hn hrn hC hK a.density₁
  have hcard : Fintype.card (Slots m R) = m - 2 * R := Fintype.card_fin _
  suffices hf : Feasible C K ε R (Fintype.card (Slots m R)) by rwa [hcard] at hf
  refine ⟨Context m R, H, H, Slots m R, Observed (Slots m R) V A F B, V, A,
    Joint (Slots m R) V A P F B, W, W, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, a.experiment x y K, x, y, Plan.decode l,
    by linarith, v, Plan.valid₀ v₀ hK, Plan.valid₁ v₁ hK, htv,
    h.zero.cost ref (hq false) hp (he false) K a.density₀,
    h.one.cost ref (hq true) hp (he true) K a.density₁, ?_, ?_⟩
  · exact Plan.comparison₀ v hn' l (b.second.discard a.core)
      ((a.weighted₀ l x K).symm.trans_le e₀)
      (b.second.cost_le a h.ref₁ hC hr (by omega) (h.one.history_cost (he true)))
  · exact Plan.comparison₁ v hn' l (b.first.discard a.core)
      ((a.weighted₁ l y K).symm.trans_le e₁)
      (b.first.cost_le a h.ref₀ hC hr (by omega) (h.zero.history_cost (he false)))

end UniversalClique.HistoryChain.Records
