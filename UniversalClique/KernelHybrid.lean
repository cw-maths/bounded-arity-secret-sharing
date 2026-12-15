module

public import UniversalClique.FiniteSwap

/-!
# Replacing a product of observations by conditional kernels

Replace one factor at a time. At each replacement the test consists of
the common base test, the unreplaced observations and the kernels that
have already been substituted. The errors add over the factors.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

variable {Ω I : Type} [Fintype Ω]

theorem hybrid (p g : Ω → ℝ) (x k : I → Ω → ℝ) (S : Finset I) (ε : I → ℝ)
    (herr : ∀ i ∈ S, ∀ T ⊆ S, ∀ U ⊆ S, i ∉ T → i ∉ U →
      |∑ z, p z * ((x i z - k i z) * (g z * (∏ j ∈ T, x j z) * ∏ j ∈ U, k j z))| ≤ ε i) :
    |(∑ z, p z * (g z * ∏ i ∈ S, x i z)) - ∑ z, p z * (g z * ∏ i ∈ S, k i z)| ≤
      ∑ i ∈ S, ε i := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i S hi ih =>
    let g' (z : Ω) := g z * k i z
    have hs : S ⊆ insert i S := subset_insert _ _
    have hstep := herr i (mem_insert_self _ _) S hs ∅ (empty_subset _) hi (notMem_empty _)
    have hrest : |(∑ z, p z * (g' z * ∏ j ∈ S, x j z)) -
        ∑ z, p z * (g' z * ∏ j ∈ S, k j z)| ≤ ∑ j ∈ S, ε j := by
      refine ih g' ?_
      intro j hj T hT U hU hjT hjU
      have hiU : i ∉ U := fun h => hi (hU h)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have h := herr j (hs hj) T (hT.trans hs) (insert i U) (insert_subset_insert i hU)
        hjT (by simp [hji,hjU])
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun z _ => ?_))) h
      rw [prod_insert hiU]
      unfold g'
      ring
    rw [sum_insert hi]
    refine (abs_sub_le _ (∑ z, p z * (g' z * ∏ j ∈ S, x j z)) _).trans (add_le_add ?_ ?_)
    · rw [← sum_sub_distrib]
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun z _ => ?_))) hstep
      rw [prod_insert hi, prod_empty]
      unfold g'
      ring
    · simpa only [prod_insert hi, g', mul_assoc] using hrest

private theorem prod_abs_bound (T : Finset I) (f : I → ℝ) (hf : ∀ i ∈ T, |f i| ≤ 1) :
    |∏ i ∈ T, f i| ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ih fun j hj => hf j
      (mem_insert_of_mem hj))).trans (hf i (mem_insert_self i T))

/-- The observation used for factor i need only reveal the base test
and the other factors and kernels. -/
theorem hybrid_reads (p g : Ω → ℝ) (x k : I → Ω → ℝ) (S : Finset I) (ε : I → ℝ)
    {Y : Type} (y : I → Ω → Y) (hg : ∀ z, |g z| ≤ 1)
    (hx : ∀ i ∈ S, ∀ z, |x i z| ≤ 1) (hk : ∀ i ∈ S, ∀ z, |k i z| ≤ 1)
    (hr : ∀ i ∈ S, Reads (y i) g ∧ ∀ j ∈ S, i ≠ j → Reads (y i) (x j) ∧ Reads (y i) (k j))
    (herr : ∀ i ∈ S, ∀ f : Ω → ℝ, Reads (y i) f → (∀ z, |f z| ≤ 1) →
      |∑ z, p z * ((x i z - k i z) * f z)| ≤ ε i) :
    |(∑ z, p z * (g z * ∏ i ∈ S, x i z)) - ∑ z, p z * (g z * ∏ i ∈ S, k i z)| ≤
      ∑ i ∈ S, ε i := by
  refine hybrid p g x k S ε ?_
  intro i hi T hT U hU hiT hiU
  refine herr i hi (fun z => g z * (∏ j ∈ T, x j z) * ∏ j ∈ U, k j z) ?_ ?_
  · intro a b he
    obtain ⟨hbase,hother⟩ := hr i hi
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (hbase a b he) ?_) ?_
    · exact prod_congr rfl fun j hj =>
        (hother j (hT hj) (fun e => hiT (e.symm ▸ hj))).1 a b he
    · exact prod_congr rfl fun j hj =>
        (hother j (hU hj) (fun e => hiU (e.symm ▸ hj))).2 a b he
  intro z
  rw [abs_mul, abs_mul]
  apply (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (prod_abs_bound U (fun j => k j z) (fun j hj => hk j (hU hj) z))).trans
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (prod_abs_bound T (fun j => x j z) (fun j hj => hx j (hT hj) z))).trans (hg z)

end UniversalClique.FiniteScore
