module

public import UniversalClique.MeanTest

/-!
# Conditional estimates on the support of the history draw

Null histories have zero conditional mass by definition. Discard them
before using the conditional test, and restore them in the final sum.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

open Merge
open scoped Classical

variable {T Ω W V A X : Type} [Fintype T] [Fintype Ω] [Fintype W] [Fintype V] [Fintype A] [Fintype X]

private theorem support_sum (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (f : T → ℝ) :
    (∑ t : {t // 0 < w t}, w t.val * f t.val) = ∑ t, w t * f t := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun t => 0 < w t) (by simp) (fun t => w t * f t),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases (hw t).eq_or_lt with h|h
  · simp [← h]
  · simp [h]

theorem supported_test (w : T → ℝ) (q p : T → Ω → ℝ)
    (i j : T → Endpoint Ω W V A) (u v : T → W → X) (B : T → Finset Ω)
    (C K ε : ℝ) (R N : ℕ) (hK : 0 ≤ K)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hq : ∀ t z, 0 ≤ q t z) (hp : ∀ t z, 0 ≤ p t z)
    (hdom : ∀ t z, 0 < q t z → 0 < p t z) (hq1 : ∀ t, 0 < w t → ∑ z, q t z = 1)
    (hind : ∀ t, 0 < w t → IndependentVertices (i t) (j t) (p t))
    (hfill : ∀ t, 0 < w t → SeparateFillings (i t) (j t) (p t))
    (hl : ∀ t, 0 < w t → Screens (p t) (B t) (i t).observe (j t).observe (u t))
    (hr : ∀ t, 0 < w t → Screens (p t) (B t) (j t).observe (i t).observe (v t))
    (herr : ∑ t, w t * ∑ z ∈ B t, q t z ≤ ε)
    (hpair : ∑ t, w t * kl (q t) (comparison (i t) (j t) (q t) (p t)) ≤
      8 * C / R + 8 * C / ((N : ℝ) - R))
    (hu : ∑ t, w t * (i t).armCost (q t) (p t) ≤ 4 * C / ((N : ℝ) - R))
    (hv : ∑ t, w t * (j t).armCost (q t) (p t) ≤ 4 * C / ((N : ℝ) - R)) :
    ∑ t, w t * ∑ z ∈ B t, p t z *
      ((i t).projected (q t) (p t) (u t) K (u t ((i t).observe z)) *
       (j t).projected (q t) (p t) (v t) K (v t ((j t).observe z))) ≤ testError C K ε R N := by
  let S := {t // 0 < w t}
  have hs : ∑ t : S, w t.val = 1 := by
    simpa only [mul_one, hw1] using support_sum w hw (fun _ => 1)
  rw [← support_sum w hw] at herr hpair hu hv ⊢
  exact projected_mean_test (fun t : S => w t.val) (fun t => q t.val) (fun t => p t.val)
    (fun t => i t.val) (fun t => j t.val) (fun t => u t.val) (fun t => v t.val)
    (fun t => B t.val) C K ε R N hK (fun t => hw t.val) hs (fun t => hq t.val)
    (fun t => hp t.val) (fun t => hdom t.val) (fun t => hq1 t.val t.property)
    (fun t => hind t.val t.property) (fun t => hfill t.val t.property)
    (fun t => hl t.val t.property) (fun t => hr t.val t.property) herr hpair hu hv

end UniversalClique.RelativeEntropy
