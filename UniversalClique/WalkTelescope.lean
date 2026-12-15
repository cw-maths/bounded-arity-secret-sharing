module

public import UniversalClique.Sample

/-!
# The cost of a complete walk through the helper endpoints

For a fixed walk and fixed offsets, the marginal differences telescope
first along the row order, then across consecutive groups. Submodularity
bounds the result by the entropy increment of that stage's endpoints.
These increments in turn telescope across all stages.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset PhysicalBudget SubmodularBudget

variable {k : ℕ}

private theorem sum_step {n : ℕ} (a : ℕ → ℝ) (f : Fin n → ℝ)
    (hf : ∀ i, f i = a (i.val + 1) - a i.val) :
    (∑ i, f i) = a n - a 0 := by
  calc
    _ = ∑ i : Fin n, (a (i.val + 1) - a i.val) := sum_congr rfl fun i _ => hf i
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => a (i + 1) - a i), sum_range_sub]

private theorem first_step {n : ℕ} (i : Fin n) :
    Prefix.first n (i.val + 1) = insert i (Prefix.first n i.val) := by
  ext r
  simp only [Prefix.first, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem column_step (s : Row k → Offset k) (j : Offset k) :
    past dataAt (pos s (j.val + 1)) = univ.image (site s j) ∪ prior s j := by
  rw [← advance_eq]
  have h : advance (pos s j.val) univ = pos s (j.val + 1) := by
    funext i
    simp [advance, pos, Nat.add_assoc]
  rw [h]

section General

variable {α : Type} [DecidableEq α]
  (H : Finset α → ℝ)
  (hmono : Monotone H)
  (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)

include hmono hsub in
private theorem step_bound {E F A B : Finset α} (hef : E ⊆ F) :
    (H (B ∪ E) - H (B ∪ F)) - (H (A ∪ E) - H (A ∪ F)) ≤ H F - H E := by
  have hi : E ⊆ (A ∪ E) ∩ F := subset_inter subset_union_right hef
  have hu : A ∪ F ⊆ (A ∪ E) ∪ F := union_subset_union subset_union_left (Subset.refl _)
  have hn := hmono (union_subset_union (Subset.refl B) hef)
  linarith only [hmono hi, hmono hu, hsub (A ∪ E) F, hn]

include hmono hsub in
private theorem singleton_cover (hzero : 0 ≤ H ∅) (S : Finset α) :
    H S - H ∅ ≤ ∑ x ∈ S, H {x} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hs := hsub {x} S
    have hn := hzero.trans (hmono (empty_subset ({x} ∩ S)))
    rw [singleton_union] at hs
    rw [sum_insert hx]
    linarith only [hs, hn, ih]

end General


variable (s : Row k → Offset k) (π : Equiv.Perm (Row k))

/-- The view before a group. The index n can equal the width after the last group. -/
private def groupAt (i : Stage k) (n : ℕ) :=
  past dataAt (pos s n) ∪ univ.image (fun p => guardAt p (s p)) ∪ {selector i}

/-- The view after the first n sites of this group in the specified order. -/
private def rowAt (i : Stage k) (j : Offset k) (n : ℕ) :=
  groupAt s i j.val ∪ ((Prefix.first (rows k) n).map π.toEmbedding).image (site s j)

private theorem row_zero (i : Stage k) (j : Offset k) :
    rowAt s π i j 0 = groupAt s i j.val := by
  simp [rowAt, Prefix.first]

private theorem row_next (i : Stage k) (j : Offset k) (r : Row k) :
    rowAt s π i j (r.val + 1) = insert (site s j (π r)) (priorView s π i j r) := by
  rw [rowAt, first_step, map_insert, image_insert, union_insert]
  rfl

private theorem row_end (i : Stage k) (j : Offset k) :
    rowAt s π i j (rows k) = groupAt s i (j.val + 1) := by
  rw [rowAt, Prefix.first_all le_rfl, map_univ_equiv]
  unfold groupAt
  rw [column_step]
  unfold prior
  ac_rfl

private theorem sum_rows (Q : Finset (Participant k) → ℝ) (i : Stage k) (j : Offset k) :
    (∑ r : Row k, (Q (insert (site s j (π r)) (priorView s π i j r)) -
      Q (priorView s π i j r))) = Q (groupAt s i (j.val + 1)) - Q (groupAt s i j.val) := by
  rw [← row_end s π i j, ← row_zero s π i j]
  refine sum_step (fun n => Q (rowAt s π i j n)) _ ?_
  intro r
  rw [row_next]
  rfl

private theorem sum_groups (Q : Finset (Participant k) → ℝ) (i : Stage k) :
    (∑ j : Offset k, ∑ r : Row k, (Q (insert (site s j (π r)) (priorView s π i j r)) -
      Q (priorView s π i j r))) = Q (groupAt s i (width k)) - Q (groupAt s i 0) :=
  sum_step (fun n => Q (groupAt s i n)) _ (sum_rows s π Q i)

variable (H : Finset (Participant k) → ℝ)
  (hm : Monotone H)
  (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)

include hm hsub in
private theorem stage_bound (w : Sample k) (i : Stage k) :
    (∑ j : Offset k, ∑ r : Row k, tally H s π w i j r) ≤
      H (endpoint (i.val + 1) w) - H (endpoint i.val w) := by
  let Q := fun B => H (B ∪ endpoint i.val w) - H (B ∪ endpoint (i.val + 1) w)
  calc
    _ = ∑ j : Offset k, ∑ r : Row k, (Q (insert (site s j (π r)) (priorView s π i j r)) -
        Q (priorView s π i j r)) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
      simp only [Q, tally, insert_union]
      ring
    _ = _ := sum_groups s π Q i
    _ ≤ _ := step_bound H hm hsub (endpoint_mono i w)

include hm hsub in
/-- The total charge of any walk is at most the increase in entropy
of its two helper banks. No averaging or success condition is needed. -/
theorem tally_endpoints (w : Sample k) :
    (∑ i : Stage k, ∑ j : Offset k, ∑ r : Row k, tally H s π w i j r) ≤
      H (endpoint (stages k) w) - H (endpoint 0 w) := by
  refine (sum_le_sum fun i _ => stage_bound s π H hm hsub w i).trans_eq ?_
  exact sum_step (fun n => H (endpoint n w)) _ fun _ => rfl

/-- Bound every walk by the sum of physical singleton costs. -/
theorem tally_sum (H : Finset (Participant k) → ℝ) (hz : H ∅ = 0) (hm : Monotone H)
    (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (s : Row k → Offset k) (π : Equiv.Perm (Row k)) (w : Sample k) :
    (∑ i : Stage k, ∑ j : Offset k, ∑ r : Row k, tally H s π w i j r) ≤
      ∑ x, H {x} := by
  refine (tally_endpoints s π H hm hsub w).trans ?_
  exact (sub_le_sub (hm (subset_univ _)) (hm (empty_subset _))).trans
    (singleton_cover H hm hsub hz.ge univ)

end UniversalClique.Walk
