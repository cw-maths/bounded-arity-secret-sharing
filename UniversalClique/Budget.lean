module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite sums in the physical-share reduction

These are deterministic inequalities from Section 3 of the universal-clique draft.
They are phrased in terms of the arrays of entropy increments. They do not assume
that a particular entropy function has already been shown to supply the arrays.
-/

@[expose] public section

namespace UniversalClique.Budget

open Finset

private theorem decreasing_sum (L : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range L, (f j - f (j + 1))) = f 0 - f L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    ring

private theorem increasing_sum (L : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range L, (f (j + 1) - f j)) = f L - f 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    ring

/-- Fix one row and the offsets of the other rows. The first argument of
    a is the absolute column in the chosen row. Its second argument is the
    common displacement of the other rows. The inner difference compares
    revealing none and all of the other rows' next shares.
    This identity retains both subtracted boundary terms. -/
theorem row_identity (L : ℕ) (a : ℕ → ℕ → ℝ) :
    (∑ s ∈ range L, ∑ j ∈ range L, (a (s + j) j - a (s + j) (j + 1))) =
      (∑ s ∈ range L, (a s 0 - a (s + L) L)) +
      (∑ j ∈ range L, (a (L + j) (j + 1) - a j (j + 1))) := by
  calc
    _ = ∑ s ∈ range L, ∑ j ∈ range L,
        ((a (s + j) j - a (s + (j + 1)) (j + 1)) +
          (a (s + 1 + j) (j + 1) - a (s + j) (j + 1))) := by
      refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
      rw [show s + 1 + j = s + (j + 1) by omega]
      ring
    _ = _ := by
      simp only [sum_add_distrib]
      apply congrArg₂ (· + ·)
      · refine sum_congr rfl fun s _ => ?_
        simpa only [Nat.add_zero] using decreasing_sum L (fun j => a (s + j) j)
      · rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        simpa only [Nat.zero_add] using increasing_sum L (fun s => a (s + j) (j + 1))

/-- The two positive boundary contributions use disjoint halves of the row.
    This charges each physical data site once, even with unequal costs.
    No monotonicity of the array is needed. -/
theorem row_charge (L : ℕ) (a : ℕ → ℕ → ℝ) (h : ℕ → ℝ)
    (ha : ∀ c < 2 * L, ∀ j ≤ L, 0 ≤ a c j ∧ a c j ≤ h c) :
    (∑ s ∈ range L, ∑ j ∈ range L, (a (s + j) j - a (s + j) (j + 1))) ≤
      ∑ c ∈ range (2 * L), h c := by
  rw [row_identity, two_mul, sum_range_add]
  apply add_le_add
  · refine sum_le_sum fun s hs => ?_
    have hs' := mem_range.mp hs
    exact (sub_le_self _ (ha (s + L) (by omega) L le_rfl).1).trans
      (ha s (by omega) 0 (Nat.zero_le _)).2
  · refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    exact (sub_le_self _ (ha j (by omega) (j + 1) (by omega)).1).trans
      (ha (L + j) (by omega) (j + 1) (by omega)).2

section Offsets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing one uniform coordinate by an extra independent uniform draw
    preserves the sum, up to the number of choices of that extra draw. -/
theorem sum_overwrite (L : ℕ) (i : ι) (f : (ι → Fin L) → ℝ) :
    (∑ s : ι → Fin L, ∑ x : Fin L, f (Function.update s i x)) =
      L * ∑ s : ι → Fin L, f s := by
  let swap : ((ι → Fin L) × Fin L) → ((ι → Fin L) × Fin L) :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨s, x⟩
    simp [swap]
  let e : ((ι → Fin L) × Fin L) ≃ ((ι → Fin L) × Fin L) := ⟨swap, swap, hs, hs⟩
  calc
    _ = ∑ z : (ι → Fin L) × Fin L, f (e z).1 := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ z : (ι → Fin L) × Fin L, f z.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_sum]

/-- The uniform average form of (13) for a fixed choice of stage and helpers.
    The total cost t at each group is bounded by row increments d plus the
    cost ε of revealing the guards. The guard cost sums over groups to at
    most the cost of the selected guards. For each row and each fixing of
    all offsets except that row, its increments admit the stated array a.

    The conclusion charges every column of each data row h and every guard
    g with coefficient 1/L². All arrays use real-valued costs. -/
theorem average_charge (L : ℕ) (hL : 0 < L)
    (t ε : (ι → Fin L) → ℕ → ℝ) (d : ι → (ι → Fin L) → ℕ → ℝ)
    (h : ι → ℕ → ℝ) (g : ι → Fin L → ℝ)
    (hpoint : ∀ s j, j < L → t s j ≤ (∑ i, d i s j) + ε s j)
    (hguard : ∀ s, (∑ j ∈ range L, ε s j) ≤ ∑ i, g i (s i))
    (hrow : ∀ (i : ι) (s : ι → Fin L), ∃ a : ℕ → ℕ → ℝ,
      (∀ c < 2 * L, ∀ j ≤ L, 0 ≤ a c j ∧ a c j ≤ h i c) ∧
      (∀ (x : Fin L) (j : ℕ), j < L →
        d i (Function.update s i x) j ≤ a (x.val + j) j - a (x.val + j) (j + 1))) :
    (∑ s : ι → Fin L, ∑ j ∈ range L, t s j) /
        ((Fintype.card (ι → Fin L) : ℝ) * L) ≤
      (∑ i, ((∑ c ∈ range (2 * L), h i c) + ∑ x, g i x)) / (L : ℝ) ^ 2 := by
  let F (i : ι) (s : ι → Fin L) := (∑ j ∈ range L, d i s j) + g i (s i)
  let W (i : ι) := (∑ c ∈ range (2 * L), h i c) + ∑ x, g i x
  let n := (Fintype.card (ι → Fin L) : ℝ)
  have hs (s : ι → Fin L) : (∑ j ∈ range L, t s j) ≤ ∑ i, F i s := by
    calc
      _ ≤ ∑ j ∈ range L, ((∑ i, d i s j) + ε s j) :=
        sum_le_sum fun j hj => hpoint s j (mem_range.mp hj)
      _ ≤ _ := by
        unfold F
        rw [sum_add_distrib, sum_comm, sum_add_distrib]
        exact add_le_add le_rfl (hguard s)
  have hi (i : ι) : L * (∑ s, F i s) ≤ n * W i := by
    rw [← sum_overwrite L i (F i)]
    calc
      _ ≤ ∑ _s : ι → Fin L, W i := by
        refine sum_le_sum fun s _ => ?_
        obtain ⟨a, ha, hd⟩ := hrow i s
        simp only [F, W, Function.update_self, sum_add_distrib]
        apply add_le_add _ le_rfl
        calc
          _ ≤ ∑ x : Fin L, ∑ j ∈ range L,
              (a (x.val + j) j - a (x.val + j) (j + 1)) :=
            sum_le_sum fun x _ => sum_le_sum fun j hj => hd x j (mem_range.mp hj)
          _ = ∑ x ∈ range L, ∑ j ∈ range L,
              (a (x + j) j - a (x + j) (j + 1)) :=
            Fin.sum_univ_eq_sum_range
              (fun x => ∑ j ∈ range L, (a (x + j) j - a (x + j) (j + 1))) L
          _ ≤ _ := row_charge L a (h i) ha
      _ = _ := by simp [n]
  have htot : L * (∑ s : ι → Fin L, ∑ j ∈ range L, t s j) ≤ n * ∑ i, W i := by
    calc
      _ ≤ L * (∑ s : ι → Fin L, ∑ i, F i s) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hs s) (by positivity)
      _ ≤ _ := by
        rw [sum_comm, mul_sum, mul_sum]
        exact sum_le_sum fun i _ => hi i
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := ι → Fin L))
  change _ / (n * L) ≤ (∑ i, W i) / (L : ℝ) ^ 2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = (L * (∑ s : ι → Fin L, ∑ j ∈ range L, t s j)) * L := by ring
    _ ≤ (n * ∑ i, W i) * L := mul_le_mul_of_nonneg_right htot (by positivity)
    _ = _ := by ring

end Offsets

/-- Any window of k consecutive nonnegative charges with start at most k
    spends at most the budget on all 4k positions. The sum is divided by k
    to give the price for a uniform random prefix. -/
theorem message_prefix_bound (k a : ℕ) (d : ℕ → ℝ) (C : ℝ)
    (hk : 0 < k) (ha : a ≤ k)
    (hd : ∀ u < 4 * k, 0 ≤ d u)
    (hbudget : (∑ u ∈ range (4 * k), d u) ≤ 225 * (4 * (k : ℝ)) * C) :
    (∑ r ∈ range k, d (a + r)) / (k : ℝ) ≤ 900 * C := by
  apply (div_le_iff₀ (show (0 : ℝ) < k by positivity)).2
  calc
    _ ≤ ∑ u ∈ range (a + k), d u := by
      rw [sum_range_add]
      apply le_add_of_nonneg_left
      refine sum_nonneg fun u hu => hd u ?_
      have hu' := mem_range.mp hu
      omega
    _ ≤ ∑ u ∈ range (4 * k), d u := by
      exact sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega)) (fun u hu _ => hd u (mem_range.mp hu))
    _ ≤ 225 * (4 * (k : ℝ)) * C := hbudget
    _ = _ := by ring

private theorem decreasing_on_range (n : ℕ) (h : ℕ → ℝ)
    (hh : ∀ u < n, h (u + 1) ≤ h u) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    h j ≤ h i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ j ih =>
    by_cases hle : i ≤ j
    · exact (hh j (by omega)).trans (ih hle (by omega))
    · have hi : i = j + 1 := by omega
      rw [hi]

/-- The final 2k summands of total correlation already cover the fall from
    the first to the middle prefix in the next-share entropy profile. -/
theorem middle_loss (k : ℕ) (h : ℕ → ℝ)
    (hh : ∀ u < 4 * k, h (u + 1) ≤ h u) :
    2 * (k : ℝ) * (h 0 - h (2 * k)) ≤
      ∑ u ∈ range (4 * k), (h 0 - h u) := by
  rw [show 4 * k = 2 * k + 2 * k by omega, sum_range_add]
  calc
    _ = ∑ _u ∈ range (2 * k), (h 0 - h (2 * k)) := by simp [mul_sub]
    _ ≤ ∑ u ∈ range (2 * k), (h 0 - h (2 * k + u)) := by
      refine sum_le_sum fun u hu => sub_le_sub_left ?_ _
      have hu' := mem_range.mp hu
      exact decreasing_on_range _ _ hh (by omega) (by omega)
    _ ≤ _ := by
      apply le_add_of_nonneg_left
      refine sum_nonneg fun u hu => sub_nonneg.mpr ?_
      have hu' := mem_range.mp hu
      exact decreasing_on_range _ _ hh (Nat.zero_le _) (by omega)

/-- A total-correlation budget of (225/4) times (4k)^2 C bounds each
    shifted average of k next-share entropy differences by 450 C. -/
theorem pair_prefix_bound (k a : ℕ) (h : ℕ → ℝ) (C : ℝ)
    (hk : 0 < k) (ha : a ≤ k)
    (hh : ∀ u < 4 * k, h (u + 1) ≤ h u)
    (hbudget : (∑ u ∈ range (4 * k), (h 0 - h u)) ≤
      (225 / 4 : ℝ) * C * (4 * (k : ℝ)) ^ 2) :
    (∑ r ∈ range k, (h (a + r) - h (a + r + 1))) / (k : ℝ) ≤ 450 * C := by
  apply (div_le_iff₀ (show (0 : ℝ) < k by positivity)).2
  calc
    _ = h a - h (a + k) := by
      simpa only [Nat.add_zero, Nat.add_assoc] using decreasing_sum k (fun u => h (a + u))
    _ ≤ h 0 - h (2 * k) := sub_le_sub
      (decreasing_on_range _ _ hh (Nat.zero_le _) (by omega))
      (decreasing_on_range _ _ hh (by omega) (by omega))
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (k : ℝ) by positivity)
      exact ((middle_loss k h hh).trans hbudget).trans_eq (by ring)

end UniversalClique.Budget
