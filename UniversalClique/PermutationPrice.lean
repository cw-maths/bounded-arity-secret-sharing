module

public import UniversalClique.Prefix

/-!
# A permutation average for a marked site and a conditioning set

For any real price D(i,A), a uniform permutation makes its average
independent of the choice of the fresh site i and the set A of a given
size. Summing the averages over the sizes of the proper prefixes gives
the mean total price along a permutation.
-/

@[expose] public section

namespace UniversalClique.PermutationPrice

open Finset Prefix

variable {b : ℕ} (D : Fin b → Finset (Fin b) → ℝ)

/-- Expected price at step r, extended by zero after the last step. -/
noncomputable def d (r : ℕ) : ℝ :=
  if hr : r < b then
    mean fun π => D (π ⟨r, hr⟩) ((first b r).map π.toEmbedding)
  else 0

/-- A permutation carrying the canonical prefix to A and its next site to i.
After mapping the prefix, we may swap any two sites outside its image. -/
private theorem exists_marked_perm (A : Finset (Fin b)) (i : Fin b) (hi : i ∉ A)
    (h : A.card < b) :
    ∃ τ : Equiv.Perm (Fin b), (first b A.card).map τ.toEmbedding = A ∧
      τ ⟨A.card, h⟩ = i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (first b A.card) A (card_first h.le)
  let j : Fin b := ⟨A.card, h⟩
  have hj : j ∉ first b A.card := by simp [j, first]
  have hσj : σ j ∉ A := by
    rw [← hσ]
    exact fun hm => hj ((mem_map' σ.toEmbedding).mp hm)
  let ρ := Equiv.swap (σ j) i
  have hfix (x : Fin b) (hx : x ∈ A) : ρ x = x :=
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hσj) (ne_of_mem_of_not_mem hx hi)
  refine ⟨σ.trans ρ, ?_, Equiv.swap_apply_left (σ j) i⟩
  change (first b A.card).map (σ.toEmbedding.trans ρ.toEmbedding) = A
  rw [← map_map, hσ]
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hfix y hy).symm ▸ hy
  · intro hx
    exact ⟨x, hx, hfix x hx⟩

theorem mean_price (A : Finset (Fin b)) (i : Fin b) (hi : i ∉ A) :
    mean (fun π => D (π i) (A.map π.toEmbedding)) = d D A.card := by
  have hc : A.card < b := by
    have h := (insert i A).card_le_univ
    rw [card_insert_of_notMem hi, Fintype.card_fin] at h
    exact h
  obtain ⟨τ, ht, hti⟩ := exists_marked_perm A i hi hc
  rw [d, dite_eq_left hc]
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
  conv_lhs => rw [← ht, map_map, ← hti]
  rfl

theorem d_nonneg (hD : ∀ i A, i ∉ A → 0 ≤ D i A) (r : ℕ) : 0 ≤ d D r := by
  unfold d
  split
  · rename_i hr
    rw [← mean_const (b := b) 0]
    apply mean_le
    intro π
    apply hD
    intro hmem
    have h' := (mem_map' π.toEmbedding).mp hmem
    simp [first] at h'
  · exact le_rfl

theorem sum_d_eq :
    (∑ r ∈ range b, d D r) =
      mean (b := b) (fun π => ∑ i : Fin b, D (π i) ((first b i.val).map π.toEmbedding)) := by
  rw [← Fin.sum_univ_eq_sum_range (d D)]
  calc
    _ = ∑ i : Fin b, mean (fun π => D (π i) ((first b i.val).map π.toEmbedding)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [d, dite_eq_left i.isLt]
    _ = _ := by
      simp only [mean, div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]

theorem sum_d_le {C : ℝ} (h : ∀ π : Equiv.Perm (Fin b),
    (∑ i : Fin b, D (π i) ((first b i.val).map π.toEmbedding)) ≤ C) :
    (∑ r ∈ range b, d D r) ≤ C := by
  rw [sum_d_eq, ← mean_const (b := b) C]
  exact mean_le h

end UniversalClique.PermutationPrice
