module

public import UniversalClique.MergeUpper
public import UniversalClique.Comparison

/-!
# Keeping common mass while reducing an arm marginal

Scale down each overfull fibre in proportion to its existing weights.
The discarded mass is exactly the total variation of the marginal.
Taking the smaller of two such sublaws handles both arms at once.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A]

theorem total (p : X → ℝ) (f : X → A) : ∑ a, marginal p f a = ∑ x, p x := by
  simpa using marginal_sum p f (fun _ => 1)

omit [Fintype A] in
theorem push_le {p q : X → ℝ} (h : ∀ x, p x ≤ q x) (f : X → A) (a : A) :
    marginal p f a ≤ marginal q f a := by
  refine sum_le_sum fun x _ => ?_
  split
  · exact h x
  exact le_rfl

theorem overlap (p q : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    1 - ∑ x, min (p x) (q x) = tv p q := by
  have hh : ∑ x, |p x - q x| = ∑ x, (p x + q x - 2 * min (p x) (q x)) := by
    refine sum_congr rfl fun x _ => ?_
    rcases le_total (p x) (q x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [tv,hh,sum_sub_distrib,sum_add_distrib,← mul_sum,hp,hq]
  ring

theorem tv_of_common {p q r : X → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hr : ∀ x, r x ≤ p x) (hs : ∀ x, r x ≤ q x) :
    tv p q ≤ 1 - ∑ x, r x := by
  rw [← overlap p q hp hq]
  exact sub_le_sub_left (sum_le_sum fun x _ => le_min (hr x) (hs x)) _

theorem trim (p : X → ℝ) (f : X → A) (q : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    ∃ r : X → ℝ, (∀ x, 0 ≤ r x) ∧ (∀ x, r x ≤ p x) ∧
      (∀ a, marginal r f a ≤ q a) ∧ 1 - ∑ x, r x = tv (marginal p f) q := by
  let s := marginal p f
  let w := fun a => min (s a) (q a) / s a
  have hs : ∀ a, 0 ≤ s a := marginal_nonneg hp f
  have hw (a) : 0 ≤ w a := div_nonneg (le_min (hs a) (hq a)) (hs a)
  have hw1 (a) : w a ≤ 1 := by
    rcases (hs a).eq_or_lt with h|h
    · simp [w,← h]
    exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact min_le_left _ _)
  let r := fun x => p x * w (f x)
  have he (a) : marginal r f a = min (s a) (q a) := by
    calc
      _ = s a * w a := by
        unfold s marginal
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : f x = a <;> simp [h,r]
      _ = _ := by
        rcases (hs a).eq_or_lt with h|h
        · simp [← h,min_eq_left (hq a)]
        exact mul_div_cancel₀ _ h.ne'
  refine ⟨r,fun x => mul_nonneg (hp x) (hw _),
    fun x => mul_le_of_le_one_right (hp x) (hw1 _),
    fun a => (he a).trans_le (min_le_right _ _),?_⟩
  rw [← total r f]
  simp only [he]
  exact overlap s q ((total p f).trans hp1) hq1

theorem trim_both (p : X → ℝ) (f g : X → A) (a b : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb1 : ∑ i, b i = 1) :
    ∃ r : X → ℝ, (∀ x, 0 ≤ r x) ∧ (∀ x, r x ≤ p x) ∧
      (∀ i, marginal r f i ≤ a i) ∧ (∀ i, marginal r g i ≤ b i) ∧
      1 - ∑ x, r x ≤ tv (marginal p f) a + tv (marginal p g) b := by
  obtain ⟨u,hu,hup,hua,he⟩ := trim p f a hp hp1 ha ha1
  obtain ⟨v,hv,hvp,hvb,hf⟩ := trim p g b hp hp1 hb hb1
  let r := fun x => min (u x) (v x)
  have ru (x) : r x ≤ u x := min_le_left _ _
  have rv (x) : r x ≤ v x := min_le_right _ _
  refine ⟨r,fun x => le_min (hu x) (hv x),fun x => (ru x).trans (hup x),
    fun i => (push_le ru f i).trans (hua i), fun i => (push_le rv g i).trans (hvb i),?_⟩
  have hh : ∑ x, (u x + v x) ≤ ∑ x, (p x + r x) := by
    refine sum_le_sum fun x _ => ?_
    unfold r
    rcases le_total (u x) (v x) with h|h
    · rw [min_eq_left h,add_comm]
      exact add_le_add_left (hvp x) _
    rw [min_eq_right h]
    exact add_le_add_left (hup x) _
  rw [sum_add_distrib,sum_add_distrib,hp1] at hh
  linarith only [hh,he,hf]

end UniversalClique.ArmRepair
