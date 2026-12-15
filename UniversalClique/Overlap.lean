module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Opposite histories and common mass

Finite singleton estimates in Section 1, Step 4. A context can include the
partition of sites, the history size and the tested site. All arrays below
are over finite alphabets. No positivity of each reference atom is needed.

The inputs to the final estimate include the two density arrays and their
domination by the full branch marginals after clipping. The identity linking
those arrays to separate histories is proved here for a multiplicative
update. Establishing that particular update for a given probabilistic model
is a separate step.
-/

@[expose] public section

namespace UniversalClique.Overlap

open scoped BigOperators

variable {X A B I : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype I]

/-- The common mass of two nonnegative arrays. -/
noncomputable def common (a b : X → ℝ) : ℝ := ∑ x, min (a x) (b x)

/-- Averaged retained density with respect to the original singleton law.
Here `r` is a history update density and `f` is a one-site tilt. -/
noncomputable def retained (α : A → ℝ) (r f : A → X → ℝ) (x : X) : ℝ :=
  ∑ a, α a * (r a x * f a x)

/-- Merged weight at one site averaged over two independently drawn
histories. The two history updates are multiplied at each reference atom. -/
noncomputable def merged (p : X → ℝ) (α : A → ℝ) (β : B → ℝ)
    (r f : A → X → ℝ) (s g : B → X → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ x, α a * β b * (p x * r a x * s b x) * (f a x * g b x)

/-- Product sampling separates the two density averages even when each
tilt depends on every coordinate of the tested site. -/
theorem merged_eq (p : X → ℝ) (α : A → ℝ) (β : B → ℝ)
    (r f : A → X → ℝ) (s g : B → X → ℝ) :
    merged p α β r f s g =
      ∑ x, p x * (retained α r f x * retained β s g x) := by
  unfold merged retained
  calc
    _ = ∑ a, ∑ x, ∑ b, α a * β b * (p x * r a x * s b x) * (f a x * g b x) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, α a * β b * (p x * r a x * s b x) * (f a x * g b x) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- The squared mean is bounded by the second moment. -/
theorem square_mean_le (p u : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    (∑ x, p x * u x) ^ 2 ≤ ∑ x, p x * u x ^ 2 := by
  let t := ∑ x, p x * u x
  have h : (∑ x, (2 * t * (p x * u x) - t ^ 2 * p x)) ≤ ∑ x, p x * u x ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    nlinarith only [mul_nonneg (hp x) (sq_nonneg (u x - t))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1] at h
  change 2 * t * t - t ^ 2 * 1 ≤ _ at h
  change t ^ 2 ≤ _
  linarith only [h]

/-- A product of two nonnegative densities dominates squared overlapping
mass after integrating against the common reference probability. -/
theorem common_sq_le (p u v : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    common (fun x => p x * u x) (fun x => p x * v x) ^ 2 ≤
      ∑ x, p x * (u x * v x) := by
  have hmin : common (fun x => p x * u x) (fun x => p x * v x) =
      ∑ x, p x * min (u x) (v x) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (hp x))]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (hp x))]
  rw [hmin]
  refine (square_mean_le p (fun x => min (u x) (v x)) hp hp1).trans ?_
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x)
  rw [pow_two]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hu x) (hv x)) (hu x)

/-- Single-context version for two independent history draws. -/
theorem common_sq_le_merged (p : X → ℝ) (α : A → ℝ) (β : B → ℝ)
    (r f : A → X → ℝ) (s g : B → X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hu : ∀ x, 0 ≤ retained α r f x) (hv : ∀ x, 0 ≤ retained β s g x) :
    common (fun x => p x * retained α r f x) (fun x => p x * retained β s g x) ^ 2 ≤
      merged p α β r f s g := by
  rw [merged_eq]
  exact common_sq_le _ _ _ hp hp1 hu hv

/-- Lost mass in passing from the full array `q` to a clipped array `a`. -/
noncomputable def loss (q a : X → ℝ) : ℝ := ∑ x, (q x - a x)

/-- Clipping can reduce common mass by at most the sum of the two losses. -/
theorem common_sub_loss_le (q₀ q₁ a b : X → ℝ)
    (ha : ∀ x, a x ≤ q₀ x) (hb : ∀ x, b x ≤ q₁ x) :
    common q₀ q₁ - (loss q₀ a + loss q₁ b) ≤ common a b := by
  unfold common loss
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply le_min
  · linarith only [min_le_left (q₀ x) (q₁ x), hb x]
  · linarith only [min_le_right (q₀ x) (q₁ x), ha x]

/-- Average over arbitrary contexts. The two clipping losses and the
pre-clipping privacy overlap need be controlled only on average. -/
theorem mean_common_bound (w : I → ℝ) (p q₀ q₁ u v : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i x, 0 ≤ v i x)
    (ha : ∀ i x, p i x * u i x ≤ q₀ i x)
    (hb : ∀ i x, p i x * v i x ≤ q₁ i x)
    (t : ℝ) (ht : 0 ≤ t)
    (hl : t ≤ ∑ i, w i * (common (q₀ i) (q₁ i) -
      (loss (q₀ i) (fun x => p i x * u i x) +
       loss (q₁ i) (fun x => p i x * v i x)))) :
    t ^ 2 ≤ ∑ i, w i * (∑ x, p i x * (u i x * v i x)) := by
  let z := fun i => common (fun x => p i x * u i x) (fun x => p i x * v i x)
  have hbound : t ≤ ∑ i, w i * z i := by
    refine hl.trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (common_sub_loss_le _ _ _ _ (ha i) (hb i)) (hw i)
  calc
    t ^ 2 ≤ (∑ i, w i * z i) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hbound hbound ht (ht.trans hbound)
    _ ≤ ∑ i, w i * z i ^ 2 := square_mean_le w z hw hw1
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (common_sq_le (p i) (u i) (v i) (hp i) (hp1 i) (hu i) (hv i)) (hw i)

omit [Fintype X] in
/-- A pointwise clipping bound is preserved after averaging over histories. -/
theorem retained_le (p : X → ℝ) (α : A → ℝ) (r f q : A → X → ℝ)
    (hα : ∀ a, 0 ≤ α a) (hclip : ∀ a x, p x * r a x * f a x ≤ q a x) (x : X) :
    p x * retained α r f x ≤ ∑ a, α a * q a x := by
  unfold retained
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ = α a * (p x * r a x * f a x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hclip a x) (hα a)

/-- With identical full singleton laws, mean total clipping loss at most
one half implies a merged one-site expectation of at least one quarter.
Both history alphabets and the tested alphabet may be arbitrarily large. -/
theorem privacy_mean_merged (w : I → ℝ) (p q : I → X → ℝ)
    (α : I → A → ℝ) (β : I → B → ℝ)
    (r f : I → A → X → ℝ) (s g : I → B → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hq1 : ∀ i, ∑ x, q i x = 1)
    (hu : ∀ i x, 0 ≤ retained (α i) (r i) (f i) x)
    (hv : ∀ i x, 0 ≤ retained (β i) (s i) (g i) x)
    (ha : ∀ i x, p i x * retained (α i) (r i) (f i) x ≤ q i x)
    (hb : ∀ i x, p i x * retained (β i) (s i) (g i) x ≤ q i x)
    (hl : (∑ i, w i * (loss (q i) (fun x => p i x * retained (α i) (r i) (f i) x) +
       loss (q i) (fun x => p i x * retained (β i) (s i) (g i) x))) ≤ 1 / 2) :
    1 / 4 ≤ ∑ i, w i * merged (p i) (α i) (β i) (r i) (f i) (s i) (g i) := by
  simp_rw [merged_eq]
  rw [show (1 : ℝ) / 4 = (1 / 2 : ℝ) ^ 2 by ring]
  refine mean_common_bound w p q q (fun i => retained (α i) (r i) (f i))
    (fun i => retained (β i) (s i) (g i)) hw hw1 hp hp1 hu hv ha hb _ (by norm_num) ?_
  have hfull : ∀ i, common (q i) (q i) = 1 := by
    intro i
    simpa only [common, min_self] using hq1 i
  simp only [hfull, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  linarith only [hl]

end UniversalClique.Overlap
