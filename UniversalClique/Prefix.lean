module

public import UniversalClique.Budget
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm

/-!
# Uniform permutations and the entropy profile

Averaging the entropies of subsets over a uniform permutation gives a function
of their size alone. Its first differences are expected next-site entropies.
The second differences give the averaged conditional mutual informations in
the prefix calculation. All averages here are finite arithmetic means.
-/

@[expose] public section

namespace UniversalClique.Prefix

open Finset

variable {b : ℕ}

/-- First r places in a permutation of b positions, stopping at b. -/
def first (b r : ℕ) : Finset (Fin b) := univ.filter fun i => i.val < r

theorem card_first {r : ℕ} (hr : r ≤ b) : (first b r).card = r := by
  have hm : (first b r).map Fin.valEmbedding = range r := by
    ext u
    simp only [first, mem_map, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hu
      exact ⟨⟨u, hu.trans_le hr⟩, hu, rfl⟩
  rw [← card_map (f := Fin.valEmbedding), hm, card_range]

theorem first_all {r : ℕ} (hr : b ≤ r) : first b r = univ := by
  exact filter_true_of_mem fun i _ => i.isLt.trans_le hr

/-- Permutation average. -/
noncomputable def mean (f : Equiv.Perm (Fin b) → ℝ) : ℝ :=
  (∑ π, f π) / (Fintype.card (Equiv.Perm (Fin b)) : ℝ)

theorem mean_sub (f g : Equiv.Perm (Fin b) → ℝ) :
    mean (fun π => f π - g π) = mean f - mean g := by
  rw [mean, sum_sub_distrib, sub_div]
  rfl

theorem mean_const (x : ℝ) : mean (b := b) (fun _ => x) = x := by
  have hp : (Fintype.card (Equiv.Perm (Fin b)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]

theorem mean_le {f g : Equiv.Perm (Fin b) → ℝ} (hle : ∀ π, f π ≤ g π) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun π _ => hle π) (by positivity)

/-- Mean entropy of the first r positions. -/
noncomputable def level (H : Finset (Fin b) → ℝ) (r : ℕ) : ℝ :=
  mean fun π => H ((first b r).map π.toEmbedding)

/-- The entropy profile h in the physical reduction. -/
noncomputable def profile (H : Finset (Fin b) → ℝ) (r : ℕ) : ℝ :=
  level H (r + 1) - level H r

/-- Every fixed set of positions yields the same average as the initial
    segment of the same size. -/
theorem mean_set (H : Finset (Fin b) → ℝ) (A : Finset (Fin b)) :
    mean (fun π => H (A.map π.toEmbedding)) = level H A.card := by
  have hc : A.card ≤ b := by simpa using A.card_le_univ
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (first b A.card) A (card_first hc)
  unfold level mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  conv_lhs => rw [← hσ, map_map]
  rfl

/-- Mean incremental entropy of an additional fixed position. -/
theorem mean_increment (H : Finset (Fin b) → ℝ) (A : Finset (Fin b)) (i : Fin b)
    (hi : i ∉ A) :
    mean (fun π => H ((insert i A).map π.toEmbedding) - H (A.map π.toEmbedding)) =
      profile H A.card := by
  rw [mean_sub, mean_set, mean_set, card_insert_of_notMem hi, profile]

/-- The next two positions may be *any* distinct fixed indices outside A. -/
theorem mean_pair (H : Finset (Fin b) → ℝ) (A : Finset (Fin b)) (i j : Fin b)
    (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    mean (fun π =>
        (H ((insert i A).map π.toEmbedding) - H (A.map π.toEmbedding)) -
        (H ((insert i (insert j A)).map π.toEmbedding) -
          H ((insert j A).map π.toEmbedding))) =
      profile H A.card - profile H (A.card + 1) := by
  have h' : i ∉ insert j A := by simp [hij, hi]
  rw [mean_sub, mean_increment H A i hi, mean_increment H _ i h', card_insert_of_notMem hj]

/-- A proper initial segment leaves at least one fresh index.
    At the final step the profile is extended by zero. -/
theorem profile_decreasing (H : Finset (Fin b) → ℝ)
    (hmono : Monotone H)
    (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (r : ℕ) (hr : r < b) : profile H (r + 1) ≤ profile H r := by
  let i : Fin b := ⟨r, hr⟩
  let A := first b r
  have hA : A.card = r := card_first hr.le
  have hi : i ∉ A := by simp [i, A, first]
  by_cases hlast : b ≤ r + 1
  · have hz : profile H (r + 1) = 0 := by
      simp only [profile, level, first_all hlast, first_all (show b ≤ r + 1 + 1 by omega),
        sub_self]
    rw [hz]
    have hm : mean (b := b) (fun _ => 0) ≤
        mean (fun π => H ((insert i A).map π.toEmbedding) - H (A.map π.toEmbedding)) := by
      apply mean_le
      intro π
      exact sub_nonneg.mpr (hmono (map_subset_map.mpr (subset_insert _ _)))
    simpa only [mean_const, mean_increment H A i hi, hA] using hm
  · let j : Fin b := ⟨r + 1, by omega⟩
    have hj : j ∉ A := by simp [j, A, first]
    have hij : i ≠ j := by simp [i, j]
    have hu : insert i A ∪ insert j A = insert i (insert j A) := by
      ext x
      simp only [mem_union, mem_insert]
      tauto
    have he : insert i A ∩ insert j A = A := by
      ext x
      simp only [mem_inter, mem_insert]
      grind
    have hm : mean (b := b) (fun _ => 0) ≤
        mean (fun π => (H ((insert i A).map π.toEmbedding) - H (A.map π.toEmbedding)) -
          (H ((insert i (insert j A)).map π.toEmbedding) -
            H ((insert j A).map π.toEmbedding))) := by
      apply mean_le
      intro π
      have hs := hsub ((insert i A).map π.toEmbedding) ((insert j A).map π.toEmbedding)
      rw [← map_union, ← map_inter, hu, he] at hs
      linarith
    rw [mean_const, mean_pair H A i j hi hj hij, hA] at hm
    exact sub_nonneg.mp hm

/-- The sum of the profile losses is exactly total correlation. -/
theorem total_loss (H : Finset (Fin b) → ℝ) (hzero : H ∅ = 0) :
    (∑ r ∈ range b, (profile H 0 - profile H r)) =
      (∑ i : Fin b, H {i}) - H univ := by
  have hz : level H 0 = 0 := by
    have h0 : first b 0 = ∅ := by simp [first]
    simp only [level, h0, map_empty, hzero, mean_const]
  have hb : level H b = H univ := by
    simp only [level, first_all (le_refl b), map_univ_equiv, mean_const]
  have hfirst (i : Fin b) : profile H 0 = mean (fun π => H {π i}) := by
    have h := mean_set H {i}
    simpa only [profile, hz, sub_zero, map_singleton, Equiv.coe_toEmbedding,
      card_singleton, Nat.zero_add] using h.symm
  have hsum : (∑ _ ∈ range b, profile H 0) = ∑ i : Fin b, H {i} := by
    rw [← Fin.sum_univ_eq_sum_range (fun _ => profile H 0)]
    calc
      _ = ∑ i : Fin b, mean (fun π => H {π i}) := sum_congr rfl fun i _ => hfirst i
      _ = mean (b := b) (fun π => ∑ i : Fin b, H {π i}) := by
        simp only [mean, div_eq_mul_inv, ← sum_mul]
        rw [sum_comm]
      _ = _ := by
        have he (π : Equiv.Perm (Fin b)) :
            (∑ i : Fin b, H {π i}) = ∑ i : Fin b, H {i} :=
          Equiv.sum_comp π (fun i => H {i})
        simp only [he, mean_const]
  rw [sum_sub_distrib, hsum]
  have ht : (∑ r ∈ range b, profile H r) = H univ := by
    unfold profile
    rw [sum_range_sub, hb, hz, sub_zero]
  rw [ht]

end UniversalClique.Prefix
