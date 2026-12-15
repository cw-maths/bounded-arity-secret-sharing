module

public import UniversalClique.Budget
public import Mathlib.Tactic.Linarith

/-!
# The guard and data budget for a polymatroid

We take a normalized, monotone, submodular function H on the physical sites
after fixing a stage and its helper choices. In the entropy application H is
conditional on the selector and lower helpers. No independence of shares is
used. The offsets and group number range uniformly over all possibilities.
-/

@[expose] public section

namespace UniversalClique.SubmodularBudget

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/-- The data in the first v i positions in each row i. -/
def past (X : ι → ℕ → α) (v : ι → ℕ) : Finset α :=
  univ.biUnion fun i => (range (v i)).image (X i)

/-- Advance the indicated rows once. -/
def advance (v : ι → ℕ) (A : Finset ι) (i : ι) : ℕ :=
  if i ∈ A then v i + 1 else v i

/-- Prefix lengths at group j for the offset vector s. -/
def pos {L : ℕ} (s : ι → Fin L) (j : ℕ) (i : ι) : ℕ := (s i).val + j

/-- The increment from the next site of row i, with side observations W. -/
noncomputable def incr (H : Finset α → ℝ) (X : ι → ℕ → α)
    (W : Finset α) (v : ι → ℕ) (i : ι) : ℝ :=
  H (insert (X i (v i)) (past X v ∪ W)) - H (past X v ∪ W)

/-- Total correlation of the next group, given the prefix and W. -/
noncomputable def tc (H : Finset α → ℝ) (X : ι → ℕ → α)
    (W : Finset α) (v : ι → ℕ) : ℝ :=
  (∑ i, incr H X W v i) - (H (past X (advance v univ) ∪ W) - H (past X v ∪ W))

omit [DecidableEq ι] in
private theorem past_mono (X : ι → ℕ → α) {v u : ι → ℕ} (hle : v ≤ u) :
    past X v ⊆ past X u := by
  intro x
  simp only [past, mem_biUnion, mem_univ, true_and, mem_image, mem_range]
  rintro ⟨i, j, hj, rfl⟩
  exact ⟨i, j, lt_of_lt_of_le hj (hle i), rfl⟩

private theorem past_insert (X : ι → ℕ → α) (v : ι → ℕ)
    {A : Finset ι} {i : ι} (hi : i ∉ A) :
    past X (advance v (insert i A)) =
      insert (X i (v i)) (past X (advance v A)) := by
  ext x
  simp only [past, mem_biUnion, mem_univ, true_and, mem_image, mem_range, mem_insert]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    by_cases he : k = i
    · subst k
      simp [advance] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact Or.inr ⟨i, j, by simpa [advance, hi] using h, rfl⟩
      · exact Or.inl (by rw [h])
    · exact Or.inr ⟨k, j, by simpa [advance, he] using hj, rfl⟩
  · rintro (rfl | ⟨k, j, hj, rfl⟩)
    · exact ⟨i, v i, by simp [advance], rfl⟩
    · by_cases he : k = i
      · subst k
        simp [advance, hi] at hj
        exact ⟨i, j, by simp [advance]; omega, rfl⟩
      · exact ⟨k, j, by simpa [advance, he] using hj, rfl⟩

variable {H : Finset α → ℝ}
  (hmono : Monotone H)
  (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
  (hzero : H ∅ = 0)

include hmono hsub in
private theorem diminishing {A B : Finset α} (hAB : A ⊆ B) (x : α) :
    H (insert x B) - H B ≤ H (insert x A) - H A := by
  have hi : A ⊆ (insert x A) ∩ B := subset_inter (subset_insert _ _) hAB
  have hu : insert x B ⊆ (insert x A) ∪ B :=
    insert_subset (mem_union_left _ (mem_insert_self _ _)) subset_union_right
  linarith only [hmono hi, hmono hu, hsub (insert x A) B]

include hmono hsub in
private theorem chain (X : ι → ℕ → α) (v : ι → ℕ) (A : Finset ι) :
    (∑ i ∈ A, incr H X ∅ (advance v (univ.erase i)) i) ≤
      H (past X (advance v A)) - H (past X v) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : advance v ∅ = v := by funext i; simp [advance]
    simp [he]
  | @insert i A hi ih =>
    have hv : advance v A ≤ advance v (univ.erase i) := by
      intro k
      by_cases he : k = i
      · subst k; simp [advance, hi]
      · by_cases hk : k ∈ A <;> simp [advance, he, hk]
    have hd := diminishing hmono hsub (past_mono X hv) (X i (v i))
    have ei : advance v (univ.erase i) i = v i := by simp [advance]
    rw [sum_insert hi, past_insert X v hi]
    simp only [incr, union_empty, ei] at ih ⊢
    linarith only [hd, ih]

include hmono hsub hzero in
omit [Fintype ι] in
private theorem extra_cost (W : ι → α) (A : Finset α) (S : Finset ι) :
    H (A ∪ S.image W) - H A ≤ ∑ i ∈ S, H {W i} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hd := diminishing hmono hsub (empty_subset (A ∪ S.image W)) (W x)
    rw [hzero, Finset.insert_empty] at hd
    rw [image_insert, union_insert, sum_insert hx]
    linarith only [hd, ih]

include hmono hsub in
private theorem point_charge (X : ι → ℕ → α) (v : ι → ℕ) (W : Finset α) :
    tc H X W v ≤
      (∑ i, (incr H X ∅ v i - incr H X ∅ (advance v (univ.erase i)) i)) +
      ((H (past X v ∪ W) - H (past X v)) -
        (H (past X (advance v univ) ∪ W) - H (past X (advance v univ)))) := by
  have hw : (∑ i, incr H X W v i) ≤ ∑ i, incr H X ∅ v i := by
    refine sum_le_sum fun i _ => ?_
    simp only [incr, union_empty]
    exact diminishing hmono hsub subset_union_left _
  rw [tc, sum_sub_distrib]
  linarith only [hw, chain hmono hsub X v univ]

private theorem next_pos {L : ℕ} (s : ι → Fin L) (j : ℕ) :
    advance (pos s j) univ = pos s (j + 1) := by
  funext i
  simp [advance, pos, Nat.add_assoc]

private theorem telescope (L : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range L, (f j - f (j + 1))) = f 0 - f L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    ring

include hmono hsub hzero in
/-- The data X and guards G are physical site labels. Only columns below
    2L are used, so X can be extended arbitrarily beyond the data rows.
    For every normalized monotone submodular H the averaged conditional
    total correlation is bounded by the combined singleton costs divided
    by L². There is no requirement of equal costs. -/
theorem total_correlation_budget (L : ℕ) (hL : 0 < L)
    (X : ι → ℕ → α) (G : ι → Fin L → α) :
    (∑ s : ι → Fin L, ∑ j ∈ range L,
      tc H X (univ.image (fun i => G i (s i))) (pos s j)) /
        ((Fintype.card (ι → Fin L) : ℝ) * L) ≤
      (∑ i, ((∑ c ∈ range (2 * L), H {X i c}) + ∑ x, H {G i x})) / (L : ℝ) ^ 2 := by
  let W (s : ι → Fin L) := univ.image (fun i => G i (s i))
  let e (s : ι → Fin L) (j : ℕ) := H (past X (pos s j) ∪ W s) - H (past X (pos s j))
  let d (i : ι) (s : ι → Fin L) (j : ℕ) :=
    incr H X ∅ (pos s j) i - incr H X ∅ (advance (pos s j) (univ.erase i)) i
  refine Budget.average_charge L hL
    (fun s j => tc H X (W s) (pos s j)) (fun s j => e s j - e s (j + 1)) d
    (fun i c => H {X i c}) (fun i x => H {G i x}) ?_ ?_ ?_
  · intro s j _
    simpa only [next_pos, d, e] using point_charge hmono hsub X (pos s j) (W s)
  · intro s
    rw [telescope L (e s)]
    have hn : 0 ≤ e s L := sub_nonneg.mpr (hmono subset_union_left)
    exact (sub_le_self _ hn).trans
      (extra_cost hmono hsub hzero (fun i => G i (s i)) (past X (pos s 0)) univ)
  · intro i s
    refine ⟨fun c j => incr H X ∅ (Function.update (pos s j) i c) i, ?_, ?_⟩
    · intro c _ j _
      let A := past X (Function.update (pos s j) i c)
      simp only [incr, Function.update_self, union_empty]
      refine ⟨sub_nonneg.mpr (hmono (subset_insert _ _)), ?_⟩
      simpa only [hzero, sub_zero, Finset.insert_empty, A] using diminishing hmono hsub (empty_subset A) (X i c)
    · intro x j _
      have he : pos (Function.update s i x) j =
          Function.update (pos s j) i (x.val + j) := by
        funext k
        by_cases hk : k = i <;> simp [pos, hk]
      have he' : advance (pos (Function.update s i x) j) (univ.erase i) =
          Function.update (pos s (j + 1)) i (x.val + j) := by
        funext k
        by_cases hk : k = i <;> simp [advance, pos, hk, Nat.add_assoc]
      unfold d
      rw [he', he]

end UniversalClique.SubmodularBudget
