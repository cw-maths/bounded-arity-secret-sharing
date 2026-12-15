module

public import UniversalClique.ArraySide
public import UniversalClique.ArrayArms
public import UniversalClique.ProductRestriction

/-!
# The two sides of a fresh edge given all vertices and a history

At fixed vertices the event of observing a given history is rectangular
in the edge coordinates. Exchange all edges incident to one fresh site
between two draws on this event. After fixing the shared edge this
separates the tests of the two increments. Integrate the shared edge
last, using its original kernel.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (S : Finset (Fin m))

/-- Replacing any subset of the edge coordinates between two draws
yielding the same history preserves that history. -/
theorem rectangular (v : Fin m → V) (a : History m V A L)
    (x y z : Fin m × Fin m → A × A × L)
    (hx : (records m V A L).hist S (b.draw v x) = a)
    (hy : (records m V A L).hist S (b.draw v y) = a)
    (hz : ∀ e, z e = x e ∨ z e = y e) :
    (records m V A L).hist S (b.draw v z) = a := by
  obtain ⟨hs,hl⟩ := (hist_eq _ _ _).mp (hx.trans hy.symm)
  rw [← hy, hist_eq]
  constructor
  · intro i hi
    refine Prod.ext rfl ?_
    funext k
    have he := congrFun (congrArg Prod.snd (hs i hi)) k
    by_cases hik : i < k
    · rcases hz (i,k) with h|h <;> simp only [draw, ite_eq_left hik, h] at he ⊢
      · exact he
    rcases hz (k,i) with h|h <;> simp only [draw, ite_eq_right hik, h] at he ⊢
    exact he
  · intro i hi k hk hn
    have he := hl i hi k hk hn
    rcases hz (min i k,max i k) with h|h <;> simp only [label, draw, h] at he ⊢
    exact he

private theorem inc_agree (i : Fin m) (hi : i ∉ S) (v : Fin m → V)
    (x y : Fin m × Fin m → A × A × L)
    (he : ∀ k, k ≠ i → x (min i k,max i k) = y (min i k,max i k)) :
    (records m V A L).inc S i (b.draw v x) = (records m V A L).inc S i (b.draw v y) := by
  rw [inc_eq]
  constructor
  · refine Prod.ext rfl ?_
    funext k
    rcases lt_trichotomy i k with h|h|h
    · have e := he k h.ne'
      simp only [min_eq_left h.le, max_eq_right h.le] at e
      simp only [draw, ite_eq_left h, e]
    · subst k
      simp [draw]
    · have e := he k h.ne
      simp only [min_eq_right h.le, max_eq_left h.le] at e
      simp only [draw, ite_eq_right (not_lt_of_ge h.le), e]
  · intro k hk
    simp only [label, draw, he k (fun h => hi (h ▸ hk))]

theorem atHistory_zero (v : Fin m → V) (a : History m V A L)
    (h : b.atHistory S v a (fun _ => 1) = 0) (t : (Fin m × Fin m → A × A × L) → ℝ) :
    b.atHistory S v a t = 0 := by
  unfold atHistory at h ⊢
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (prod_nonneg (fun _ _ => b.e_nn _ _ _ _))
      (by split <;> norm_num))).mp h
  apply sum_eq_zero
  intro y hy
  have he := hz y hy
  split
  next hya =>
    rw [ite_eq_left hya, mul_one] at he
    unfold edges
    rw [he, zero_mul]
  · exact mul_zero _

theorem side_mul (i k : Fin m) (hne : i ≠ k) (v : Fin m → V) (a : History m V A L)
    (e : A × A × L) (f : Increment m V A L → ℝ) (h : V × A → ℝ) :
    b.side S i k v a e (fun x => f x * h (x.1.1, x.1.2 k)) =
      b.side S i k v a e f * h (v i, if i < k then e.1 else e.2.1) := by
  rw [side, side, div_mul_eq_mul_div]
  apply congrArg (· / b.atHistory S v a (fun _ => 1))
  unfold atHistory
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc, ite_mul, zero_mul]
  rcases lt_or_gt_of_ne hne with hik|hik
  · simp [records, draw, min_eq_left hik.le, max_eq_right hik.le, hik]
  · simp [records, draw, min_eq_right hik.le, max_eq_left hik.le, hik, hik.not_gt]

theorem side_one (i k : Fin m) (v : Fin m → V) (a : History m V A L)
    (e : A × A × L) (ha : b.atHistory S v a (fun _ => 1) ≠ 0) :
    b.side S i k v a e (fun _ => 1) = 1 := div_self ha

private theorem fixed (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (v : Fin m → V) (a : History m V A L) (e : A × A × L)
    (f g : Increment m V A L → ℝ) :
    let u := fun y => b.draw v (Function.update y (min i k,max i k) e)
    b.atHistory S v a (fun y => f ((records m V A L).inc S i (u y)) *
      g ((records m V A L).inc S k (u y))) =
    b.atHistory S v a (fun _ => 1) *
      (b.side S i k v a e f * b.side S k i v a e g) := by
  intro u
  by_cases hz : b.atHistory S v a (fun _ => 1) = 0
  · rw [b.atHistory_zero S v a hz, hz, zero_mul]
  let F := fun y => f ((records m V A L).inc S i (u y))
  let G := fun y => g ((records m V A L).inc S k (u y))
  have H : b.atHistory S v a (fun y => F y * G y) * b.atHistory S v a (fun _ => 1) =
      b.atHistory S v a F * b.atHistory S v a G := by
    refine @swap_product _ _ _ _ _ (b.edges v)
      (fun y => (records m V A L).hist S (b.draw v y) = a)
      (fun y => inferInstanceAs (Decidable ((records m V A L).hist S (b.draw v y) = a)))
      (fun j => j.1 = i ∨ j.2 = i)
      (fun j => inferInstanceAs (Decidable (j.1 = i ∨ j.2 = i))) F G ?_ ?_ ?_
    · intro x y hx hy
      apply b.rectangular S v a x y _ hx hy
      intro j
      split <;> simp
    · intro x y
      apply congrArg f
      apply b.inc_agree S i hi v
      intro j hj
      by_cases he : (min i j,max i j) = (min i k,max i k)
      · rw [he, Function.update_self, Function.update_self]
      rw [Function.update_of_ne he, Function.update_of_ne he]
      have h : min i j = i ∨ max i j = i := (le_total i j).imp min_eq_left max_eq_left
      exact ite_eq_left h
    · intro x y
      apply congrArg g
      apply b.inc_agree S k hk v
      intro j hj
      by_cases he : (min k j,max k j) = (min i k,max i k)
      · rw [he, Function.update_self, Function.update_self]
      rw [Function.update_of_ne he, Function.update_of_ne he]
      have hji : j ≠ i := by
        rintro rfl
        exact he (by rw [min_comm, max_comm])
      have h : ¬(min k j = i ∨ max k j = i) := by
        rcases le_total k j with h|h
        · simp [min_eq_left h, max_eq_right h,hne.symm,hji]
        · simp [min_eq_right h, max_eq_left h,hne.symm,hji]
      exact ite_eq_right h
  have hb : b.side S k i v a e g = b.atHistory S v a G / b.atHistory S v a (fun _ => 1) := by
    unfold side
    rw [min_comm k i,max_comm k i]
  rw [hb]
  change b.atHistory S v a (fun y => F y * G y) =
    b.atHistory S v a (fun _ => 1) *
      ((b.atHistory S v a F / b.atHistory S v a (fun _ => 1)) * _)
  rw [← mul_assoc, mul_div_cancel₀ _ hz, ← mul_div_assoc, ← H, mul_div_cancel_right₀ _ hz]

/-- A shared edge still has its original law after observing the history.
The two updates away from that edge can be made independently. -/
theorem factor (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (v : Fin m → V) (a : History m V A L) (f g : Increment m V A L → ℝ)
    (l : A × A × L → ℝ) :
    b.atHistory S v a (fun y =>
      f ((records m V A L).inc S i (b.draw v y)) *
      g ((records m V A L).inc S k (b.draw v y)) * l (y (min i k,max i k))) =
    b.atHistory S v a (fun _ => 1) * ∑ e, b.edges v (min i k,max i k) e *
      (b.side S i k v a e f * b.side S k i v a e g * l e) := by
  have hlo : min i k ∉ S := by
    rcases le_total i k with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hhi : max i k ∉ S := by
    rcases le_total i k with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  conv_lhs =>
    rw [atHistory, resample (b.edges v) (fun _ => b.e_sum _ _ _) (min i k,max i k)]
    simp only [mul_sum]
    rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm, ← mul_assoc (b.atHistory S v a (fun _ => 1)), ← b.fixed S i k hi hk hne v a e f g]
  unfold atHistory
  simp only [mul_sum, sum_mul, b.untouched S _ _ hlo hhi, Function.update_self]
  refine sum_congr rfl fun y _ => ?_
  split <;> ring

end UniversalClique.ArrayModel.Kernels
