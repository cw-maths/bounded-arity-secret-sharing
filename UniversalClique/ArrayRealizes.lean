module

public import UniversalClique.ArrayIdentify
public import UniversalClique.ArrayModel
public import UniversalClique.ArraySiteFits
public import UniversalClique.BankTagged
public import UniversalClique.CoreTagged
public import UniversalClique.GlobalMerge

/-!
# Realizing both one-history experiments in the finite array

Reindex a site using the same permutation in both branches. The
individual histories are drawn from their actual global laws. All
reference hypotheses and decoder identities follow from the kernels.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open RelativeEntropy HistoryChain PartitionSampling PartitionSampling.Template
open _root_.UniversalClique.Disjoint
open scoped Classical

variable {m R : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (v₀ : Fin m → V) (hm : 2 * R ≤ m) (hR : 0 < R)
  (μ : Bool → Outcome m V A L → ℝ)
  (hμ : ∀ s z, 0 ≤ μ s z) (hμ1 : ∀ s, ∑ z, μ s z = 1)
  (hd : ∀ s z, 0 < μ s z → 0 < b.law z)
  (d : Fin m → Fin m → Site m V A → Site m V A → L → Bool)

theorem fits₀ :
    Records.Fits (records m V A L) (tests d) (μ false) b.law hm false (reading hm V A L)
      ((b.sources v₀ hm hR μ hμ hμ1 hd).plan.test₀ (decoder hm d)) := by
  refine ⟨rfl, rfl, reading_view hm d false, b.fits_single₀ v₀ hm hR μ hμ hμ1 hd,
    fun t _ => b.screen hm d false t, ?_⟩
  intro j a i k hne ha f g
  let p := (b.sources v₀ hm hR μ hμ hμ1 hd).plan
  let t := p.test₀ (decoder hm d)
  have hc := p.coupling₀ j a i k hne
  have hcore := CorePair.tagged i k ((b.pool R).w_nn j i) ((b.pool R).w_nn j k)
    ((b.pool R).p_sum j i) ((b.pool R).p_sum j k) ((b.pool R).edge_nn j i k hne)
  have hpair := BankCoupling.tagged hcore Prod.fst Prod.fst
    (p.first.post j i a) (p.first.post j k a) (p.second.prior j i) (p.second.prior j k)
    (p.first.post_sum j i a) (p.first.post_sum j k a)
    (p.second.prior_sum j i) (p.second.prior_sum j k)
  refine b.pair_test hm d false j a i k hne ha
    (p.onePair₀ j a i k) (t.left j i k) (t.right j i k) (fun z => CorePair.label z.1)
    (t.fail j i k) hc.nonneg
    ((b.fits_single₀ v₀ hm hR μ hμ hμ1 hd j i a ha).trans hc.left_marginal.symm)
    ((b.fits_single₀ v₀ hm hR μ hμ hμ1 hd j k a ha).trans hc.right_marginal.symm) hpair ?_ f g
  intro z
  change (decoder hm d (j,i,k,z.1) z.2.1 z.2.2) = true ↔
    decoder hm d (j,i,k,z.1) z.2.1 z.2.2 ≠ false
  cases decoder hm d (j,i,k,z.1) z.2.1 z.2.2 <;> decide

theorem fits₁ :
    Records.Fits (records m V A L) (tests d) (μ true) b.law hm true (reading hm V A L)
      ((b.sources v₀ hm hR μ hμ hμ1 hd).plan.test₁ (decoder hm d)) := by
  refine ⟨rfl, rfl, reading_view hm d true, b.fits_single₁ v₀ hm hR μ hμ hμ1 hd,
    fun t _ => b.screen hm d true t, ?_⟩
  intro j a i k hne ha f g
  let p := (b.sources v₀ hm hR μ hμ hμ1 hd).plan
  let t := p.test₁ (decoder hm d)
  have hc := p.coupling₁ j a i k hne
  have hcore := CorePair.tagged i k ((b.pool R).w_nn j i) ((b.pool R).w_nn j k)
    ((b.pool R).p_sum j i) ((b.pool R).p_sum j k) ((b.pool R).edge_nn j i k hne)
  have hpair := BankCoupling.tagged hcore Prod.fst Prod.fst
    (p.first.prior j i) (p.first.prior j k) (p.second.post j i a) (p.second.post j k a)
    (p.first.prior_sum j i) (p.first.prior_sum j k)
    (p.second.post_sum j i a) (p.second.post_sum j k a)
  refine b.pair_test hm d true j a i k hne ha
    (p.onePair₁ j a i k) (t.left j i k) (t.right j i k) (fun z => CorePair.label z.1)
    (t.fail j i k) hc.nonneg
    ((b.fits_single₁ v₀ hm hR μ hμ hμ1 hd j i a ha).trans hc.left_marginal.symm)
    ((b.fits_single₁ v₀ hm hR μ hμ hμ1 hd j k a ha).trans hc.right_marginal.symm) hpair ?_ f g
  intro z
  change !(decoder hm d (j,i,k,z.1) z.2.1 z.2.2) = true ↔
    decoder hm d (j,i,k,z.1) z.2.1 z.2.2 ≠ true
  cases decoder hm d (j,i,k,z.1) z.2.1 z.2.2 <;> decide

theorem realizes :
    Records.Realizes (records m V A L) (tests d) μ b.law hm (reading hm V A L)
      (b.sources v₀ hm hR μ hμ hμ1 hd) (decoder hm d) :=
  ⟨b.fits₀ v₀ hm hR μ hμ hμ1 hd d, b.fits₁ v₀ hm hR μ hμ hμ1 hd d,
    b.external_reference v₀ hm false (μ false) (hμ false) (hμ1 false) (hd false),
    b.external_reference v₀ hm true (μ true) (hμ true) (hμ1 true) (hd true)⟩

end UniversalClique.ArrayModel.Kernels
