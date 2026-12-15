module

public import UniversalClique.ArmProduct

/-!
# Independent projections of a product law

Take a second draw of the entire array. Exchanging the coordinates
of a chosen block between the two draws preserves their joint mass.
Consequently a test on that block is independent of every test of
its complement. The argument applies to arbitrary signed tests.
-/

@[expose] public section

namespace UniversalClique.VertexBlocks

open Finset

variable {I V J B : Type*} [Fintype I] [Fintype V] [DecidableEq I]
  (p : I → V → ℝ) (hp : ∀ i, ∑ y, p i y = 1)

include hp in
theorem factor_on (f g : (I → V) → ℝ) (S : Finset I)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∉ S, x i = y i) → g x = g y) :
    (∑ v : I → V, (∏ i, p i (v i)) * (f v * g v)) =
      (∑ v, (∏ i, p i (v i)) * f v) * ∑ v, (∏ i, p i (v i)) * g v := by
  let w (x : I → V) := ∏ i, p i (x i)
  have hw : ∑ x, w x = 1 := by
    unfold w
    rw [← Fintype.prod_sum (κ := fun _ : I => V) p]
    simp [hp]
  let swap : (I → V) × (I → V) → (I → V) × (I → V) := fun z =>
    ((fun i => if i ∈ S then z.1 i else z.2 i),
     (fun i => if i ∈ S then z.2 i else z.1 i))
  have hs : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [swap, hi]
  let e : (I → V) × (I → V) ≃ (I → V) × (I → V) := ⟨swap, swap, hs, hs⟩
  let F (z : (I → V) × (I → V)) := w z.1 * f z.1 * (w z.2 * g z.2)
  have he (x y : I → V) : F (e (x,y)) = w x * (f x * g x) * w y := by
    have hx : f (swap (x,y)).1 = f x := hf _ _ fun i hi => by simp [swap,hi]
    have hy : g (swap (x,y)).2 = g x := hg _ _ fun i hi => by simp [swap,hi]
    have hxy : w (swap (x,y)).1 * w (swap (x,y)).2 = w x * w y := by
      unfold w
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [swap,hi,mul_comm]
    change w (swap (x,y)).1 * f (swap (x,y)).1 *
      (w (swap (x,y)).2 * g (swap (x,y)).2) = _
    rw [hx, hy, mul_mul_mul_comm, hxy]
    ring
  have h := Equiv.sum_comp e F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [he, ← mul_sum, hw, mul_one] at h
  simpa only [F, ← mul_sum, ← sum_mul, w] using h

omit [Fintype I] [Fintype V] in
private theorem unchanged (f : (I → V) → ℝ) (x y : I → V) (S : Finset I)
    (h : ∀ i ∈ S, ∀ z b, f (Function.update z i b) = f z)
    (he : ∀ i ∉ S, x i = y i) : f x = f y := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    exact congrArg f (funext fun i => he i (notMem_empty _))
  | @insert i s hi ih =>
    rw [← h i (mem_insert_self _ _) x (y i)]
    apply ih _ (fun k hk => h k (mem_insert_of_mem hk))
    intro k hk
    by_cases e : k = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact he k (by simp [hk,e])

include hp in
/-- Product tests factor as soon as each input coordinate can influence
at most one of them. -/
theorem factor (f g : (I → V) → ℝ)
    (h : ∀ i, (∀ v y, f (Function.update v i y) = f v) ∨
      (∀ v y, g (Function.update v i y) = g v)) :
    (∑ v : I → V, (∏ i, p i (v i)) * (f v * g v)) =
      (∑ v, (∏ i, p i (v i)) * f v) * ∑ v, (∏ i, p i (v i)) * g v := by
  classical
  let S := univ.filter fun i => ∀ v y, g (Function.update v i y) = g v
  apply factor_on p hp f g S
  · intro x y he
    apply unchanged f x y Sᶜ
    · intro i hi
      exact (h i).resolve_right fun hg => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,hg⟩)
    · intro i hi
      exact he i (by simpa using hi)
  · exact fun x y => unchanged g x y S (fun _ hi => (mem_filter.mp hi).2)

include hp in
/-- Independence of arbitrary tests of projections to pairwise disjoint
sets of coordinates. Empty projections and empty families are allowed. -/
theorem independent [Fintype J] (S : J → Finset I)
    (hS : ∀ j k, j ≠ k → Disjoint (S j) (S k)) (π : J → (I → V) → B)
    (hπ : ∀ j v v', (∀ i ∈ S j, v i = v' i) → π j v = π j v')
    (h : J → B → ℝ) :
    (∑ v : I → V, (∏ i, p i (v i)) * ∏ j, h j (π j v)) =
      ∏ j, ∑ v : I → V, (∏ i, p i (v i)) * h j (π j v) := by
  classical
  suffices ∀ s : Finset J, (∑ v : I → V, (∏ i, p i (v i)) * ∏ j ∈ s, h j (π j v)) =
      ∏ j ∈ s, ∑ v : I → V, (∏ i, p i (v i)) * h j (π j v) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mul_one]
    rw [← Fintype.prod_sum (κ := fun _ : I => V) p]
    simp [hp]
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    rw [← ih]
    refine factor_on p hp (fun v => h j (π j v)) (fun v => ∏ k ∈ s, h k (π k v)) (S j)
      (fun x y he => congrArg (h j) (hπ j x y he)) ?_
    intro x y he
    refine prod_congr rfl fun k hk => congrArg (h k) (hπ k x y ?_)
    intro i hi
    exact he i fun hji => disjoint_left.mp (hS j k (by rintro rfl; contradiction)) hji hi

end UniversalClique.VertexBlocks
