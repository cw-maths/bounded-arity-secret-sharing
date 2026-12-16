module

public import UniversalClique.SplitReplicaTilt

/-!
# The divergence costs of the two replica changes of law

For each change the density depends only on the retained triple.
Consequently the additional copies and unused physical keys contribute
zero to the relative entropy, with no assumption on their alphabet size.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy

private theorem kl_density {Ω : Type} [Fintype Ω] (q p f : Ω → ℝ)
    (h : ∀ z, q z = p z * f z) :
    kl q p = ∑ z, q z * Real.log (f z) := by
  refine sum_congr rfl fun z _ => ?_
  by_cases he : p z = 0
  · rw [h,he,zero_mul,zero_mul,zero_mul]
  rw [h,mul_div_cancel_left₀ _ he]

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (T B : Finset (Fin k)) (D : ℕ) (hp : v.Marginals p)

include hp

theorem repNative_nn (y : SplitSpace k D X) : 0 ≤ v.repNative p T B D y :=
  mul_nonneg (Replica.product_nn (v.repLatent T) (fun w => p w.1)
    (v.repLatent_nn T) (fun _ => hp.nonneg _) y)
    (v.splitLikelihood_nn p T B hp _)

theorem repSplit_nn (y : SplitSpace k D X) : 0 ≤ v.repSplit p T B D y :=
  mul_nonneg (v.repNative_nn p T B D hp y) (v.msgRatio_nn T B _)

theorem repNative_sum : ∑ y, v.repNative p T B D y = 1 := by
  have h := marginal_sum (v.repNative p T B D) (repTriple T B) (fun _ => 1)
  rw [v.repNative_triple p T B D hp] at h
  simpa only [mul_one,v.messageProduct_sum] using h.symm

theorem repSplit_sum : ∑ y, v.repSplit p T B D y = 1 := by
  have h := marginal_sum (v.repSplit p T B D) (repTriple T B) (fun _ => 1)
  rw [v.repSplit_triple p T B D hp] at h
  simp only [mul_one] at h
  exact h.symm.trans (split_sum _ (v.original_nn T B) (v.original_sum T B))

theorem repNative_cost :
    kl (v.repNative p T B D) (v.repProduct p T D) =
      kl (v.messageProduct T B) (v.tripleProduct p T B) := by
  let f (a : Triple T B X) := v.splitLikelihood p T B (a.1,a.2.2)
  rw [kl_density (v.repNative p T B D) (v.repProduct p T D) (f ∘ repTriple T B) (fun _ => rfl),
    kl_density _ _ f (v.messageProduct_factor p T B hp),
    ← v.repNative_triple p T B D hp]
  exact (marginal_sum _ _ (fun a => Real.log (f a))).symm

theorem repSplit_cost :
    kl (v.repSplit p T B D) (v.repNative p T B D) =
      kl (v.comparison T B) (v.messageProduct T B) := by
  let f (a : Triple T B X) := v.msgRatio T B a.2
  rw [kl_density (v.repSplit p T B D) (v.repNative p T B D) (f ∘ repTriple T B) (fun _ => rfl),
    kl_density _ _ f (v.comparison_ratio T B),
    ← v.repSplit_triple p T B D hp]
  exact (marginal_sum _ _ (fun a => Real.log (f a))).symm

end UniversalClique.FiniteSetup
