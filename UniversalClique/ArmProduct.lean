module

public import UniversalClique.ArmEnergy
public import UniversalClique.ArmBudget
public import Mathlib.Data.Fintype.Pi

/-!
# A singleton with a product of arm laws

The vertex is sampled first. Each arm has its own distribution given
the vertex, and the arms are conditionally independent. Resampling a
single arm preserves the singleton law, even on atoms of mass zero.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmProduct

open Finset

variable {V I L : Type} [Fintype V] [Fintype I] [Fintype L] [DecidableEq I]
variable {w : V → ℝ} {p : V → I → L → ℝ}

/-- Reference singleton mass. -/
def site (w : V → ℝ) (p : V → I → L → ℝ) (x : V × (I → L)) :=
  w x.1 * ∏ i, p x.1 i (x.2 i)

omit [Fintype V] [Fintype L] [DecidableEq I] in
theorem site_nn (hw : ∀ v, 0 ≤ w v) (hp : ∀ v i a, 0 ≤ p v i a) (x : V × (I → L)) :
    0 ≤ site w p x :=
  mul_nonneg (hw _) (prod_nonneg fun i _ => hp _ i _)

omit [Fintype V] in
theorem prod_sum (hp : ∀ v i, ∑ a, p v i a = 1) (v : V) :
    ∑ y : I → L, (∏ j, p v j (y j)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : I => L) (p v)]
  simp [hp]

theorem site_sum (hw : ∑ v, w v = 1) (hp : ∀ v i, ∑ a, p v i a = 1) :
    ∑ x, site w p x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [site, ← mul_sum, prod_sum hp, mul_one, hw]

omit [Fintype V] in
private theorem swap_sum (hp : ∀ v i, ∑ a, p v i a = 1)
    (v : V) (i : I) (f : (I → L) → ℝ) :
    ∑ y : I → L, (∏ j, p v j (y j)) * f y =
      ∑ a, p v i a * ∑ y : I → L, (∏ j, p v j (y j)) * f (Function.update y i a) := by
  let swap : L × (I → L) → L × (I → L) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have hs : Function.Involutive swap := by
    rintro ⟨a, y⟩
    simp [swap]
  let e : L × (I → L) ≃ L × (I → L) := ⟨swap, swap, hs, hs⟩
  let F (z : L × (I → L)) := p v i z.1 * ((∏ j, p v j (z.2 j)) * f z.2)
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← mul_sum, ← sum_mul, hp, one_mul]
    _ = ∑ z, F (e z) := (Equiv.sum_comp e F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have he : (∏ j ∈ univ.erase i, p v j (Function.update y i a j)) =
          ∏ j ∈ univ.erase i, p v j (y j) := by
        refine prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      change p v i (y i) *
        ((∏ j, p v j (Function.update y i a j)) * f (Function.update y i a)) = _
      rw [← mul_prod_erase univ (fun j => p v j (Function.update y i a j)) (mem_univ i),
        ← mul_prod_erase univ (fun j => p v j (y j)) (mem_univ i),
        Function.update_self, he]
      ring

/-- Sample a fresh arm at i and fill every other coordinate independently
from the original product. An unused copy of arm i is integrated out. -/
theorem resample (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1) (i : I)
    (f : V × (I → L) → ℝ) :
    ∑ x, site w p x * f x = ∑ v, w v * ∑ a, p v i a *
      ∑ y : I → L, (∏ j, p v j (y j)) * f (v, Function.update y i a) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [site, mul_assoc, ← mul_sum]
  exact congrArg (w v * ·) (swap_sum hp v i (fun y => f (v, y)))

/-- The test-function independence needed by the orthogonality argument. -/
theorem arms (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1) :
    ArmEnergy.IndependentArms (site w p) Prod.fst (fun i x => x.2 i) := by
  intro i j hne h
  refine ⟨fun v => ∑ a, p v j a * h (v, a), fun g => ?_⟩
  rw [resample w hp j, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [Function.update_self, Function.update_of_ne hne, site, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  ring

open RelativeEntropy
open scoped Classical

/-- The vertex observation of a site has its original law. -/
theorem vertex_mass (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1) (v : V) :
    marginal (site w p) Prod.fst v = w v := by
  have h := marginal_sum (site w p) Prod.fst (fun z => if z = v then 1 else 0)
  rw [Fintype.sum_prod_type] at h
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    ← ite_sum_zero, site, ← mul_sum, prod_sum hp] at h
  exact h

/-- Vertex and one chosen arm have the prescribed joint law. -/
theorem vertex_arm_mass (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1)
    (i : I) (v : V) (b : L) :
    marginal (site w p) (fun x => (x.1, x.2 i)) (v, b) = w v * p v i b := by
  have h := marginal_sum (site w p) (fun x => (x.1, x.2 i))
    (fun z => if z = (v, b) then 1 else 0)
  rw [resample w hp i] at h
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    Function.update_self, ← ite_sum_zero, prod_sum hp] at h
  simp only [mul_sum, mul_ite, mul_zero] at h
  rw [← Fintype.sum_prod_type (fun z : V × L =>
      if z = (v, b) then w z.1 * p z.1 i z.2 else 0)] at h
  simpa only [sum_ite_eq', mem_univ, ite_true] using h

/-- For positive-mass vertices even the explicit conditional probabilities
agree. At null vertices the conditional probabilities are set to zero. -/
theorem arm_cond (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1)
    (i : I) (v : V) (hv : w v ≠ 0) (b : L) :
    (Endpoint.mk id Prod.fst (fun x : V × (I → L) => x.2 i)).cond (site w p) v b =
      p v i b := by
  change marginal (site w p) (fun x => (x.1, x.2 i)) (v, b) /
    marginal (site w p) Prod.fst v = _
  rw [vertex_arm_mass w hp, vertex_mass w hp, mul_div_cancel_left₀ _ hv]

/-- Conditional independence for the full family of arms, sufficient for
the relative entropy row bound as well as pairwise orthogonality. -/
theorem arms_given_vertex (w : V → ℝ) (hp : ∀ v i, ∑ a, p v i a = 1) :
    ArmsGivenVertex (site w p) Prod.fst (fun i x => x.2 i) := by
  intro g
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [site, mul_assoc, ← mul_sum, vertex_mass w hp]
  by_cases hv : w v = 0
  · simp [hv]
  simp only [arm_cond w hp _ _ hv]
  rw [Fintype.prod_sum (κ := fun _ : I => L) (fun i a => p v i a * g i v a)]
  simp only [prod_mul_distrib]

/-- The complete fixed-site arm budget for a product reference. -/
theorem product_arm_budget {q : V × (I → L) → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hp : ∀ v i a, 0 ≤ p v i a)
    (hw1 : ∑ v, w v = 1) (hp1 : ∀ v i, ∑ a, p v i a = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hdom : ∀ x, 0 < q x → 0 < site w p x) :
    (∑ i, (Endpoint.mk id Prod.fst (fun x : V × (I → L) => x.2 i)).armCost q (site w p))
      ≤ kl q (site w p) :=
  arm_budget hq (site_nn hw hp) hdom hq1 (site_sum hw1 hp1) (arms_given_vertex w hp1)

end UniversalClique.ArmProduct

end
