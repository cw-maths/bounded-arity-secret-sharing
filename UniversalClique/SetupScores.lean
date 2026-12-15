module

public import UniversalClique.CompressSetup
public import UniversalClique.SampledExperiment

/-!
# Finite likelihood approximation starting from a countable setup

The observation design depends on t, the price bound and the requested
prediction error. The decoder error can then be made arbitrarily small
by choosing a suitably accurate finite compression of the same setup.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset FiniteScore

namespace FiniteSetup

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)

/-- The native likelihood at the actual sampled indices, relative to
independent draws from each key's own conditional marginal. -/
def likelihood (n D : ℕ) (p : X → Fin k → X → ℝ) :=
  scores (tagged (v.reference p)) (tagged (weights v.keyLaw)) (sampled (n := n) (D := D))

/-- The same rounding function is used at every visible coordinate. -/
def Predictable (n D t : ℕ) (r : ℝ → ℝ) (ε : ℝ) (p : X → Fin k → X → ℝ) : Prop :=
  ∀ B : Finset (Fin n), B.card = t →
    ∃ f : Sample n D k × (X × (Fin k → X)) → ℝ,
      Reads (view (rounded r (v.likelihood n D p)) B D) f ∧
      (∑ z, tagged (v.reference p) z * |v.likelihood n D p (native D B) z - f z|) ≤ ε

end FiniteSetup

/-- The finite observation design is uniform in the original setup, the
number of keys above the threshold, and the finite key alphabet. -/
theorem design_for_keys (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n D : ℕ) (L : Finset ℝ) (r : ℝ → ℝ),
      t ≤ n ∧ 0 < D ∧ (∀ x, 0 ≤ x → r x ∈ L) ∧
      ∀ k ≥ Fintype.card (Role n D), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p → v.Predictable n D t r ε p := by
  obtain ⟨n,D,L,r,hn,hD,hr,h⟩ := approximate_native t ht C ε hc hε
  refine ⟨n,D,L,r,hn,hD,hr,?_⟩
  intro k hk X _ v hw p hp
  exact h _ _ _ _ _ (v.sampled_native hc hw hp hk)

/-- The price slack and decoder error are independent of the desired
likelihood accuracy. All statements hold for one common finite setup. -/
theorem setup_scores (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n D : ℕ) (L : Finset ℝ) (r : ℝ → ℝ),
      t ≤ n ∧ 0 < D ∧ (∀ x, 0 ≤ x → r x ∈ L) ∧
      ∀ k ≥ Fintype.card (Role n D), ∀ u : Setup k, u.Implements → u.Within C →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
        ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (v : FiniteSetup k X) (p : X → Fin k → X → ℝ),
          v.Accurate δ ∧ v.setup.Within (C + 2*δ) ∧ v.Marginals p ∧ v.Predictable n D t r ε p := by
  obtain ⟨n,D,L,r,hn,hD,hr,h⟩ := design_for_keys t ht (C+1) ε (by positivity) hε
  refine ⟨n,D,L,r,hn,hD,hr,?_⟩
  intro k hk u hi hw δ hδ hδ'
  obtain ⟨X,inst,ne,v,ha,hv⟩ := Compression.finite_setup u hi hw hδ
  obtain ⟨p,hp⟩ := v.has_marginals
  refine ⟨X,inst,ne,v,p,ha,hv,hp,h k hk X v ?_ p hp⟩
  have hle : C + 2*δ ≤ C + 1 := by linarith
  exact ⟨fun i j h A hi hj => (hv.1 i j h A hi hj).trans hle,
    fun T ht i A hi => (hv.2 T ht i A hi).trans hle⟩

end UniversalClique
