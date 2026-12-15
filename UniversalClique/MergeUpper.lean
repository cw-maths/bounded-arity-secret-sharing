module

public import UniversalClique.Overlap
public import UniversalClique.Pinsker
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Discarding one history in the two-branch test

Section 1, Step 4, upper estimate. After discarding one branch's weights
we need its history only through the vertices and two columns of observed
arms. The context includes these vertices, the retained history, the
indices and all unaffected draws. We compare the joint law of the columns
to the product reference conditional on that context. With reference
columns, summing out the observed arms restores every opposite arm.

This finite argument assumes the stated disintegration of the merged
experiment, the mean column KL bound and the single-history error bound.
It does not estimate the column KL from the original history cost.
-/

@[expose] public section

namespace UniversalClique.MergeUpper

open RelativeEntropy
open scoped Classical

noncomputable section

variable {I J A X : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype X]

/-- The full L¹ distance divided by two. -/
def tv (q p : A → ℝ) : ℝ := (∑ a, |q a - p a|) / 2

/-- Changing the law of a test valued in [0,B] costs at most B times TV. -/
theorem change_test (q p g : A → ℝ) {B : ℝ}
    (hq : ∑ a, q a = 1) (hp : ∑ a, p a = 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ B) :
    ∑ a, q a * g a ≤ ∑ a, p a * g a + B * tv q p := by
  have h : (∑ a, 2 * (q a * g a - p a * g a)) ≤
      ∑ a, B * (|q a - p a| + (q a - p a)) := by
    apply Finset.sum_le_sum
    intro a _
    rcases le_total (q a) (p a) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right h (hg a).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (hg a).2 (sub_nonneg.mpr h)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hq, hp] at h
  unfold tv
  linarith only [h]

/-- Pinsker and the second-moment inequality are applied before taking a
single square root, so the KL budget is needed only on average. -/
theorem mean_tv (w : I → ℝ) (q p : I → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hq : ∀ i a, 0 ≤ q i a) (hp : ∀ i a, 0 ≤ p i a)
    (hdom : ∀ i a, 0 < q i a → 0 < p i a)
    (hq1 : ∀ i, ∑ a, q i a = 1) (hp1 : ∀ i, ∑ a, p i a = 1)
    {D : ℝ} (hD : ∑ i, w i * kl (q i) (p i) ≤ D) :
    ∑ i, w i * tv (q i) (p i) ≤ Real.sqrt (D / 2) := by
  apply Real.le_sqrt_of_sq_le
  refine (Overlap.square_mean_le w (fun i => tv (q i) (p i)) hw hw1).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hD (by norm_num : (0 : ℝ) ≤ 2))
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  unfold tv
  linarith only [pinsker_sq (hq i) (hp i) (hdom i) (hq1 i) (hp1 i)]

/-- A context i fixes everything except the two discarded columns and
the opposite arms. Each coordinate j is a crossing edge. Its observed arm
has reference mass p. Its opposite arm has reference mass r and conditional
mass fill given the observed arm. The two marginal identities refer to
the original edge kernel at the fixed vertices. Only q, the actual
column law, can correlate the observed arms in a fixed context. -/
structure Columns (I J A X : Type*) [Fintype I] [Fintype J] [Fintype A] [Fintype X] where
  w : I → ℝ
  q : I → (J → A) → ℝ
  p : I → J → A → ℝ
  r : I → J → X → ℝ
  fill : I → J → A → X → ℝ
  edge : I → J → A → X → ℝ
  w_nn : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  q_nn : ∀ i a, 0 ≤ q i a
  q_sum : ∀ i, ∑ a, q i a = 1
  p_nn : ∀ i j a, 0 ≤ p i j a
  p_sum : ∀ i j, ∑ a, p i j a = 1
  fill_nn : ∀ i j a x, 0 ≤ fill i j a x
  fill_sum : ∀ i j a, ∑ x, fill i j a x = 1
  supported : ∀ i a, 0 < q i a → 0 < ∏ j, p i j (a j)
  condition : ∀ i j a x, p i j a * fill i j a x = edge i j a x
  marginal : ∀ i j x, ∑ a, edge i j a x = r i j x

namespace Columns

variable (c : Columns I J A X)

/-- Product law of reference columns. -/
def reference (i : I) (a : J → A) : ℝ := ∏ j, c.p i j (a j)

/-- Independent draws of the opposite arms given the observed ones. -/
def updated (i : I) (a : J → A) (x : J → X) : ℝ := ∏ j, c.fill i j (a j) (x j)

/-- Original opposite arms without the discarded history's updates. -/
def original (i : I) (x : J → X) : ℝ := ∏ j, c.r i j (x j)

theorem reference_sum (i : I) : ∑ a, c.reference i a = 1 := by
  unfold reference
  rw [← Fintype.prod_sum (κ := fun _ : J => A) (c.p i)]
  simp [c.p_sum]

theorem updated_sum (i : I) (a : J → A) : ∑ x, c.updated i a x = 1 := by
  unfold updated
  rw [← Fintype.prod_sum (κ := fun _ : J => X) (fun j => c.fill i j (a j))]
  simp [c.fill_sum]

/-- Replacing both columns by independent reference draws undoes all
their updates exactly. Null observed arms cause no division here. -/
theorem undo (i : I) (x : J → X) :
    ∑ a, c.reference i a * c.updated i a x = c.original i x := by
  unfold reference updated original
  simp only [← Finset.prod_mul_distrib, c.condition]
  rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun j a => c.edge i j a (x j))]
  simp only [c.marginal]

/-- Test averaged over opposite arms given the two observed columns. -/
def average (g : I → (J → X) → ℝ) (i : I) (a : J → A) : ℝ :=
  ∑ x, c.updated i a x * g i x

/-- Mean under the actual law of the discarded columns. -/
def retained (g : I → (J → X) → ℝ) : ℝ :=
  ∑ i, c.w i * ∑ a, c.q i a * c.average g i a

/-- Mean of the test when only the retained history updates the pair. -/
def single (g : I → (J → X) → ℝ) : ℝ :=
  ∑ i, c.w i * ∑ x, c.original i x * g i x

/-- Mean conditional KL, in nats. -/
def cost : ℝ := ∑ i, c.w i * kl (c.q i) (c.reference i)

theorem restore (g : I → (J → X) → ℝ) (i : I) :
    ∑ a, c.reference i a * c.average g i a = ∑ x, c.original i x * g i x := by
  simp only [average, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, c.undo]

/-- Single retained branch. The inequality compares expectations even
when the test uses every opposite arm jointly. -/
theorem replace_columns (g : I → (J → X) → ℝ) {B D : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ B) (hD : c.cost ≤ D) :
    c.retained g ≤ c.single g + B * Real.sqrt (D / 2) := by
  have hav (i : I) (a : J → A) :
      0 ≤ c.average g i a ∧ c.average g i a ≤ B := by
    have hn (x : J → X) : 0 ≤ c.updated i a x :=
      Finset.prod_nonneg fun j _ => c.fill_nn i j (a j) (x j)
    constructor
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (hg i x).1
    · calc
        _ ≤ ∑ x, c.updated i a x * B :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg i x).2 (hn x)
        _ = B := by rw [← Finset.sum_mul, c.updated_sum, one_mul]
  have hm := mean_tv c.w c.q c.reference c.w_nn c.w_sum c.q_nn
    (fun i a => Finset.prod_nonneg fun j _ => c.p_nn i j (a j))
    c.supported c.q_sum c.reference_sum hD
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hB))
  unfold retained single
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm B, ← mul_add, ← c.restore]
  exact mul_le_mul_of_nonneg_left
    (change_test _ _ _ (c.q_sum i) (c.reference_sum i) (hav i)) (c.w_nn i)

end Columns

universe u

variable {Ω : Type u} [Fintype Ω]

/-- A branch supplies a projection of the merged law onto the unaffected
context and the opposite arms. Its failure statistic factors through this
projection. The error e is measured with the original opposite arms, and
D budgets the average KL of the discarded columns. The two branches may
have completely different projections and alphabets. -/
def HasComparison (U : Ω → ℝ) (d : Ω → Bool) (s : Bool) (f : Ω → ℝ) (K e D : ℝ) : Prop :=
  ∃ (I J A X : Type u) (hi : Fintype I) (hj : Fintype J) (ha : Fintype A) (hx : Fintype X),
    letI := hi
    letI := hj
    letI := ha
    letI := hx
    ∃ (c : Columns I J A X) (i : Ω → I) (x : Ω → J → X) (g : I → (J → X) → ℝ),
      (∀ t, (∑ ω, U ω * t (i ω) (x ω)) = c.retained t) ∧
      (∀ ω, 0 < U ω → g (i ω) (x ω) = if d ω = s then 0 else f ω) ∧
      (∀ z y, 0 ≤ g z y ∧ g z y ≤ K ^ 2) ∧ c.single g ≤ e ∧ c.cost ≤ D

theorem fail_bound {U : Ω → ℝ} {d : Ω → Bool} {s : Bool} {f : Ω → ℝ} {K e D : ℝ}
    (hU : ∀ ω, 0 ≤ U ω) (h : HasComparison U d s f K e D) :
    ∑ ω, U ω * (if d ω = s then 0 else f ω) ≤ e + K ^ 2 * Real.sqrt (D / 2) := by
  obtain ⟨I, J, A, X, hi, hj, ha, hx, c, i, x, g, law, rep, hg, he, hD⟩ := h
  refine le_trans ?_ ((c.replace_columns g (sq_nonneg _) hg hD).trans (add_le_add he le_rfl))
  rw [← law]
  apply Finset.sum_le_sum
  intro ω _
  rcases (hU ω).eq_or_lt with hz | hpos
  · simp [← hz]
  · rw [rep ω hpos]

/-- For any binary decoder one branch fails. Drop the two weights of the
other branch at price K², then replace its discarded columns. Here each
f is already the product of the two site weights from its own branch. -/
theorem merged_upper {U : Ω → ℝ} {d : Ω → Bool} {f₀ f₁ : Ω → ℝ} {K e₀ e₁ D₀ D₁ : ℝ}
    (hU : ∀ ω, 0 ≤ U ω)
    (h₀ : ∀ ω, 0 ≤ f₀ ω ∧ f₀ ω ≤ K ^ 2) (h₁ : ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ K ^ 2)
    (c₀ : HasComparison U d false f₀ K e₀ D₀) (c₁ : HasComparison U d true f₁ K e₁ D₁) :
    (∑ ω, U ω * (f₀ ω * f₁ ω)) ≤
      K ^ 2 * ((e₀ + K ^ 2 * Real.sqrt (D₀ / 2)) + (e₁ + K ^ 2 * Real.sqrt (D₁ / 2))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (fail_bound hU c₀) (fail_bound hU c₁)) (sq_nonneg K))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  rw [← mul_add, mul_left_comm (K ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (hU ω)
  cases d ω
  · simpa using mul_le_mul_of_nonneg_right (h₀ ω).2 (h₁ ω).1
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₁ ω).2 (h₀ ω).1

end

end UniversalClique.MergeUpper
