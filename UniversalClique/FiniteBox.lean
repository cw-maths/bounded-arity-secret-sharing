module

public import UniversalClique.FiniteDuplicate

/-!
# Finite box bound for a projected edge

Average over spare copies of the first endpoint to remove the
second endpoint test. Repeat with the other endpoint to remove
both first endpoint tests. The remaining moment involves four
edges between distinct rows and distinct columns.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

private theorem abs_product {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg x) hy).trans hx

/-- Each use of finite duplication contributes one diagonal term.
Equalities of the tested moments suffice for the averaging. -/
theorem box_bound {Ω : Type} [Fintype Ω] {n : ℕ} (p : Ω → ℝ)
    (r : Fin n → Fin n → Ω → ℝ) (u v : Fin n → Ω → ℝ) (a b : ℝ)
    (hn : 0 < n) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hr : ∀ i j z, |r i j z| ≤ 1) (hu : ∀ i z, |u i z| ≤ 1)
    (hv : ∀ j z, |v j z| ≤ 1)
    (ha : ∀ i j, (∑ z, p z * (r i j z * u i z * v j z)) = a)
    (he : ∀ i i' j j', (∑ z, p z * (r i j z * r i' j z * (u i z * u i' z))) =
      ∑ z, p z * (r i j' z * r i' j' z * (u i z * u i' z)))
    (hb : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (∑ z, p z * (r i j z * (r i' j z * (r i j' z * r i' j' z)))) ≤ b)
    (hb0 : 0 ≤ b) :
    a^2 ≤ Real.sqrt (b + 1 / (n : ℝ)) + 1 / (n : ℝ) := by
  let j : Fin n := ⟨0, hn⟩
  refine duplicate p (fun i z => r i j z * u i z) (v j) a _ hn hp hp1
    (fun i z => abs_product (hr i j z) (hu i z)) (hv j)
    (fun i => ha i j) ?_ (Real.sqrt_nonneg _)
  intro i i' hii'
  simp only [mul_mul_mul_comm (r i j _) (u i _) (r i' j _) (u i' _)]
  apply Real.le_sqrt_of_sq_le
  refine duplicate p (fun k z => r i k z * r i' k z) (fun z => u i z * u i' z)
    _ b hn hp hp1 (fun k z => abs_product (hr i k z) (hr i' k z))
    (fun z => abs_product (hu i z) (hu i' z)) (fun k => he i i' k j) ?_ hb0
  intro k k' hkk'
  simp only [mul_assoc]
  exact hb i i' k k' hii' hkk'

end UniversalClique.FiniteScore
