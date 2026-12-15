module

public import UniversalClique.MessageBudget

/-!
# Charging simultaneous requests to a permuted collection of upper endpoints

For each selected walk the actual request is an intermediate observation
between its lower endpoint and the upper endpoint of a matched walk.
Diminishing returns bounds the request by the drop along this matched
interval. Summing over all walks removes the matching by reindexing.
-/

@[expose] public section

namespace UniversalClique

open Finset

variable {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (H : Finset P → ℝ)
    (hmono : Monotone H)
    (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (G : Finset Ω) (L U : Ω → Finset P) (σ : Equiv.Perm Ω)
    (R : ↥G → Finset P) (B : Finset P) (x : P)

include hmono hsub in
/-- The unselected walks need only satisfy the matched endpoint inclusion.
For selected walks this inclusion follows via their request. -/
theorem walk_charge_of_complement
    (hLU : ∀ w, w ∉ G → L w ⊆ U (σ w))
    (hLR : ∀ w : ↥G, L w.val ⊆ R w)
    (hRU : ∀ w : ↥G, R w ⊆ U (σ w.val)) :
    (∑ w : ↥G, ((H (insert x (B ∪ L w.val)) - H (B ∪ L w.val)) -
      (H (insert x (B ∪ R w)) - H (B ∪ R w)))) ≤
    ∑ w : Ω, ((H (insert x (B ∪ L w)) - H (B ∪ L w)) -
      (H (insert x (B ∪ U w)) - H (B ∪ U w))) := by
  let m (S : Finset P) := H (insert x (B ∪ S)) - H (B ∪ S)
  have dim {S T : Finset P} (hst : S ⊆ T) : m T ≤ m S := by
    have hi : B ∪ S ⊆ insert x (B ∪ S) ∩ (B ∪ T) :=
      subset_inter (subset_insert _ _) (union_subset_union_right hst)
    have hu : insert x (B ∪ T) ⊆ insert x (B ∪ S) ∪ (B ∪ T) :=
      insert_subset (mem_union_left _ (mem_insert_self _ _)) subset_union_right
    unfold m
    linarith only [hmono hi, hmono hu, hsub (insert x (B ∪ S)) (B ∪ T)]
  let drop (w : Ω) := m (L w) - m (U (σ w))
  have hn (w : Ω) : 0 ≤ drop w := by
    apply sub_nonneg.mpr
    apply dim
    by_cases hw : w ∈ G
    · exact (hLR ⟨w, hw⟩).trans (hRU ⟨w, hw⟩)
    · exact hLU w hw
  calc
    _ ≤ ∑ w : ↥G, drop w.val :=
      sum_le_sum fun w _ => sub_le_sub_left (dim (hRU w)) _
    _ = ∑ w ∈ G, drop w := sum_coe_sort G drop
    _ ≤ ∑ w, drop w := sum_le_univ_sum_of_nonneg hn
    _ = (∑ w, m (L w)) - ∑ w, m (U (σ w)) := sum_sub_distrib _ _
    _ = (∑ w, m (L w)) - ∑ w, m (U w) := by
      rw [Equiv.sum_comp σ (fun w => m (U w))]
    _ = ∑ w, (m (L w) - m (U w)) := (sum_sub_distrib _ _).symm

include hmono hsub in
/-- A matching of all walks bounds the sum of the selected requests.
The right side has the original, unpermuted upper endpoints. -/
theorem walk_charge
    (hLU : ∀ w, L w ⊆ U (σ w))
    (hLR : ∀ w : ↥G, L w.val ⊆ R w)
    (hRU : ∀ w : ↥G, R w ⊆ U (σ w.val)) :
    (∑ w : ↥G, ((H (insert x (B ∪ L w.val)) - H (B ∪ L w.val)) -
      (H (insert x (B ∪ R w)) - H (B ∪ R w)))) ≤
    ∑ w : Ω, ((H (insert x (B ∪ L w)) - H (B ∪ L w)) -
      (H (insert x (B ∪ U w)) - H (B ∪ U w))) :=
  walk_charge_of_complement H hmono hsub G L U σ R B x (fun w _ => hLU w) hLR hRU

end UniversalClique
