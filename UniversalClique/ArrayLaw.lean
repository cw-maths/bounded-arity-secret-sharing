module

public import UniversalClique.ArrayRecords
public import UniversalClique.ArmProduct
public import UniversalClique.BlockLocality

/-!
# A finite array of independent vertices and conditionally independent edges

Use a full square of edge draws. Only the upper triangle supplies arms
and labels to the records, so the extra entries may have arbitrary laws.
The diagonal arm is constant.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open RelativeEntropy Finset

/-- A kernel on each pair of vertices. Each arm has its specified
marginal regardless of the vertex at the opposite endpoint. -/
structure Kernels (m : ℕ) (V A L : Type) [Fintype V] [Fintype A] [Fintype L] where
  dummy : A
  w : Fin m → V → ℝ
  p : Fin m → Fin m → V → A → ℝ
  e : Fin m × Fin m → V → V → A × A × L → ℝ
  w_nn : ∀ i v, 0 ≤ w i v
  w_sum : ∀ i, ∑ v, w i v = 1
  p_nn : ∀ i k v a, 0 ≤ p i k v a
  p_sum : ∀ i k v, ∑ a, p i k v a = 1
  e_nn : ∀ t v u x, 0 ≤ e t v u x
  e_sum : ∀ t v u, ∑ x, e t v u x = 1
  first : ∀ i k, i < k → ∀ v u, marginal (e (i,k) v u) Prod.fst = p i k v
  second : ∀ i k, i < k → ∀ v u, marginal (e (i,k) v u) (fun x => x.2.1) = p k i u

namespace Kernels

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L)

def vertices (v : Fin m → V) : ℝ := ∏ i, b.w i (v i)

def edges (v : Fin m → V) (e : Fin m × Fin m) := b.e e (v e.1) (v e.2)

def draw (v : Fin m → V) (y : Fin m × Fin m → A × A × L) : Outcome m V A L :=
  (fun i => (v i, fun k =>
    if i < k then (y (i,k)).1 else if k < i then (y (k,i)).2.1 else b.dummy),
    fun e => (y e).2.2)

/-- The array law is the pushforward of the joint vertex and edge draws. -/
def law : Outcome m V A L → ℝ :=
  marginal (ArmProduct.site b.vertices b.edges) (fun z => b.draw z.1 z.2)

theorem vertices_nn (v : Fin m → V) : 0 ≤ b.vertices v :=
  prod_nonneg fun i _ => b.w_nn i _

theorem vertices_sum : ∑ v, b.vertices v = 1 := by
  unfold vertices
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => V) b.w]
  simp [b.w_sum]

theorem law_nn (z : Outcome m V A L) : 0 ≤ b.law z :=
  marginal_nonneg (ArmProduct.site_nn b.vertices_nn (fun _ _ _ => b.e_nn _ _ _ _)) _ z

theorem law_sum : ∑ z, b.law z = 1 := by
  have hs := ArmProduct.site_sum (p := b.edges) b.vertices_sum (fun _ _ => b.e_sum _ _ _)
  simpa only [law, mul_one, hs] using marginal_sum (ArmProduct.site b.vertices b.edges)
    (fun z => b.draw z.1 z.2) (fun _ => 1)

theorem law_test (f : Outcome m V A L → ℝ) :
    (∑ z, b.law z * f z) =
      ∑ v, b.vertices v * ∑ y, (∏ e, b.edges v e (y e)) * f (b.draw v y) := by
  rw [law, marginal_sum, Fintype.sum_prod_type]
  simp only [ArmProduct.site, mul_assoc, mul_sum]

end Kernels

section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
  (p : I → T → ℝ) (hp : ∀ i, ∑ a, p i a = 1)

include hp

/-- Replace a single coordinate of a product draw by an independent draw. -/
theorem resample (i : I) (f : (I → T) → ℝ) :
    (∑ y, (∏ j, p j (y j)) * f y) =
      ∑ y, (∏ j, p j (y j)) * ∑ a, p i a * f (Function.update y i a) := by
  have h := ArmProduct.resample (p := fun _ : Unit => p) (fun _ => 1) (fun _ => hp)
    i (fun z => f z.2)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique, ArmProduct.site, one_mul] at h
  rw [h]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro a _
  ring

/-- The list of integrated coordinates may have repetitions. The full
product draw fills all of its coordinates and leaves the others unchanged. -/
theorem integrate_list (l : List I) (x : I → T) (f : (I → T) → ℝ) :
    ReadTwo.integrate p l f x =
      ∑ y : I → T, (∏ j, p j (y j)) * f (fun i => if i ∈ l then y i else x i) := by
  induction l generalizing f with
  | nil =>
    simp only [ReadTwo.integrate, List.not_mem_nil, ite_false, ← sum_mul,
      ← Fintype.prod_sum (κ := fun _ : I => T) p, hp, prod_const_one, one_mul]
  | cons i l ih =>
    rw [ReadTwo.integrate, ih]
    conv_rhs => rw [resample p hp i]
    apply sum_congr rfl
    intro y _
    apply congrArg ((∏ j, p j (y j)) * ·)
    apply sum_congr rfl
    intro a _
    apply congrArg (p i a * ·)
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

theorem integrate_product (x : I → T) (f : (I → T) → ℝ) :
    ReadTwo.integrate p univ.toList f x = ∑ y, (∏ j, p j (y j)) * f y := by
  rw [integrate_list p hp]
  simp

end

namespace Kernels

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L)

theorem law_integrate (x : Fin m × Fin m → A × A × L) (f : Outcome m V A L → ℝ) :
    (∑ z, b.law z * f z) = ∑ v, b.vertices v *
      ReadTwo.integrate (b.edges v) univ.toList (fun y => f (b.draw v y)) x := by
  rw [b.law_test]
  refine sum_congr rfl fun v _ => congrArg (b.vertices v * ·) ?_
  exact (integrate_product (b.edges v) (fun _ => b.e_sum _ _ _) x _).symm

end Kernels
end UniversalClique.ArrayModel
