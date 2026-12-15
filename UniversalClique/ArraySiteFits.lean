module

public import UniversalClique.ArraySingle
public import UniversalClique.ArraySite

/-!
# Singleton laws of the two branch tests

Projecting a full increment onto its site and reordering the coordinates
gives exactly the one-history singleton used by the comparison.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy PartitionSampling PartitionSampling.Template
open scoped Classical

variable {m R : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (v₀ : Fin m → V) (hm : 2 * R ≤ m)

theorem recode_projection (s : Bool) (j : Context m R) (i : Fin (m - 2 * R)) (a : History m V A L)
    (p : LocalSite m R V A → ℝ)
    (hp : ∀ x : Site m V A, p (recode hm V A j x) =
      b.w (site j i) x.1 * ∏ k, b.posterior v₀ (selected hm s j) (site j i) a x.1 k (x.2 k))
    (ht : ∀ g : Site m V A → ℝ,
      (∑ w, (records m V A L).one b.law (selected hm s j) (site j i) a w * g w.1) =
        ∑ v, b.w (site j i) v * ∑ x : Fin m → A,
          (∏ k, b.posterior v₀ (selected hm s j) (site j i) a v k (x k)) * g (v,x)) :
    marginal ((records m V A L).one b.law (selected hm s j) (site j i) a)
      ((reading hm V A L).obs j i) = p := by
  have test (f : LocalSite m R V A → ℝ) :
      (∑ x, marginal ((records m V A L).one b.law (selected hm s j) (site j i) a)
        ((reading hm V A L).obs j i) x * f x) = ∑ x, p x * f x := by
    rw [marginal_sum, ← (recode hm V A j).sum_comp (fun x => p x * f x)]
    refine (ht (f ∘ recode hm V A j)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [hp, Function.comp_apply, mul_sum, mul_assoc]
  funext z
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using
    test (fun x => if x = z then 1 else 0)

variable (hR : 0 < R) (μ : Bool → Outcome m V A L → ℝ)
    (hμ : ∀ u z, 0 ≤ μ u z) (hμ1 : ∀ u, ∑ z, μ u z = 1)
    (hdom : ∀ u z, 0 < μ u z → 0 < b.law z)

theorem fits_single₀ (j : Context m R) (i : Fin (m - 2 * R)) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist (selected hm false j)) a) :
    marginal ((records m V A L).one b.law (selected hm false j) (site j i) a)
      ((reading hm V A L).obs j i) =
      (b.sources v₀ hm hR μ hμ hμ1 hdom).plan.single₀ j i a :=
  b.recode_projection v₀ hm false j i a _ (b.recode_mass₀ v₀ hm hR μ hμ hμ1 hdom j i a ha)
    (b.single_test v₀ _ _ (site_fresh hm false j i) a ha)

theorem fits_single₁ (j : Context m R) (i : Fin (m - 2 * R)) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist (selected hm true j)) a) :
    marginal ((records m V A L).one b.law (selected hm true j) (site j i) a)
      ((reading hm V A L).obs j i) =
      (b.sources v₀ hm hR μ hμ hμ1 hdom).plan.single₁ j i a :=
  b.recode_projection v₀ hm true j i a _ (b.recode_mass₁ v₀ hm hR μ hμ hμ1 hdom j i a ha)
    (b.single_test v₀ _ _ (site_fresh hm true j i) a ha)

end UniversalClique.ArrayModel.Kernels
