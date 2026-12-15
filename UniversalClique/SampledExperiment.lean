module

public import UniversalClique.RawCorrelation
public import UniversalClique.ProductDivergence
public import UniversalClique.ProbeProduct
public import UniversalClique.RoleSample

/-!
# Constructing the finite native experiment from an actual key law

First draw a uniform injection of all ordinary and synthetic roles
into the available keys. The native law keeps the original joint keys.
The reference keeps the same public information and independently
draws each key from its individual conditional distribution.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset RelativeEntropy

namespace FiniteScore

variable {n D k : ℕ} {W X : Type} [Fintype W] [Fintype X]

theorem sampled_probes (r : W → ℝ) (p : W → Fin k → X → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hp : ∀ w i x, 0 ≤ p w i x)
    [Nonempty (Sample n D k)] :
    IndependentProbes (tagged (product r p)) (sampled (n := n) (D := D)) := by
  intro U g hg z hz
  have he : augmented D U ∩ native D univ = native D U := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp h₂
      exact mem_map.mpr ⟨i,(mem_filter.mp h₁).2 i rfl,rfl⟩
    · exact subset_inter (augmented_sub (by rw [ordinary_native]))
        (map_subset_map.mpr (subset_univ U))
  have hz' : 0 < product r p z.2 := by
    exact pos_of_mul_pos_right hz (by positivity : 0 ≤ (Fintype.card (Sample n D k) : ℝ)⁻¹)
  unfold sampled
  rw [tagged_pred,tagged_pred]
  refine product_pred r p hr hp ((augmented D U).map z.1) _ _
    (by rw [← map_inter,he]) _ ?_ _ hz'
  intro x y hxy
  exact hg (z.1,x) (z.1,y) (Prod.ext rfl hxy)

end FiniteScore

namespace FiniteSetup

open FiniteScore

variable {n D k : ℕ} {X : Type} [Fintype X] (u : FiniteSetup k X)

structure Marginals (p : X → Fin k → X → ℝ) : Prop where
  nonneg : ∀ w i x, 0 ≤ p w i x
  norm : ∀ w i, ∑ x, p w i x = 1
  joint : ∀ i w x, marginal (weights u.keyLaw) (coord i) (w,x) =
    weights (u.keyLaw.map Prod.fst) w * p w i x

theorem has_marginals [Nonempty X] : ∃ p, u.Marginals p := by
  obtain ⟨p,hp,hn,he⟩ := finite_factor u.keyLaw
  exact ⟨p,hp,hn,he⟩

def reference (p : X → Fin k → X → ℝ) := product (weights (u.keyLaw.map Prod.fst)) p

theorem reference_kl {C : ℝ} (hc : 0 ≤ C) (hw : u.setup.Within C)
    {p : X → Fin k → X → ℝ} (hp : u.Marginals p) (S : Finset (Fin k)) :
    kl (marginal (weights u.keyLaw) (observe S)) (marginal (u.reference p) (observe S)) ≤
      C * (S.card : ℝ)^2 := by
  unfold reference
  rw [product_kl _ _ _ (weights_nn u.keyLaw) (weights_nn _) hp.nonneg hp.norm
    (congrFun (weights_map u.keyLaw Prod.fst)) hp.joint S]
  exact u.raw_correlation hc hw S

/-- The raw hypotheses for finite likelihood approximation now follow
from the original conditional price inequalities on the finite law. -/
theorem sampled_native {C : ℝ} (hc : 0 ≤ C) (hw : u.setup.Within C)
    {p : X → Fin k → X → ℝ} (hp : u.Marginals p) (hk : Fintype.card (Role n D) ≤ k) :
    Native C (tagged (u.reference p)) (tagged (weights u.keyLaw))
      (sampled (n := n) (D := D)) := by
  let _ := sample_nonempty hk
  have hr := weights_nn (u.keyLaw.map Prod.fst)
  have hd := product_dom _ _ _ (weights_nn u.keyLaw) hr hp.nonneg
    (congrFun (weights_map u.keyLaw Prod.fst)) hp.joint
  refine ⟨?_,tagged_sum _ (product_sum _ p hp.norm (weights_sum _)),?_,
    tagged_sum _ (weights_sum _),?_,sampled_mono,sampled_symm _ _,
    sampled_probes _ _ hr hp.nonneg,?_⟩
  · intro w
    exact mul_nonneg (by positivity) (mul_nonneg (hr _) (prod_nonneg fun _ _ => hp.nonneg _ _ _))
  · intro w
    exact mul_nonneg (by positivity) (weights_nn _ _)
  · intro w hw'
    exact mul_pos (by positivity) (hd _ (pos_of_mul_pos_right hw'
      (by positivity : 0 ≤ (Fintype.card (Sample n D k) : ℝ)⁻¹)))
  intro S
  apply tagged_kl
  intro e
  simpa only [card_map] using u.reference_kl hc hw hp (S.map e)

end FiniteSetup

end UniversalClique
