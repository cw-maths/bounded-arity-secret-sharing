module

public import UniversalClique.SubmodularBudget
public import UniversalClique.Padding

/-!
# Applying the second budget to the concrete physical rows

H is a polymatroid on exactly the participants of Section 3. In the intended
application it is entropy conditioned on the fixed selector and lower helpers.
The guard and data singleton costs are charged to the total cost of *all*
participants with no assumption of equal share sizes.
-/

@[expose] public section

namespace UniversalClique.PhysicalBudget

open Finset SubmodularBudget

variable {k : ℕ}

theorem width_positive (k : ℕ) : 0 < width k := by
  unfold width choices
  positivity

/-- Extend the row labels to naturals. Only columns below 2L are used. -/
def dataAt (i : Row k) (c : ℕ) : Participant k :=
  data i ⟨c % (2 * width k), Nat.mod_lt _ (Nat.mul_pos (by decide) (width_positive k))⟩

theorem dataAt_val (i : Row k) (c : Fin (2 * width k)) :
    dataAt i c.val = data i c := by
  unfold dataAt
  exact congrArg (data i) (Fin.ext (Nat.mod_eq_of_lt c.isLt))

theorem dataAt_pos (s : Row k → Offset k) (j : Offset k) (i : Row k) :
    dataAt i (pos s j.val i) = site s j i := dataAt_val i (column (s i) j)

/-- Uniform mean of conditional total correlation over all offset vectors
    and all group numbers. Conditioning here includes the chosen guards
    and the data before each selected site. -/
noncomputable def average (H : Finset (Participant k) → ℝ) : ℝ :=
  (∑ s : Row k → Offset k, ∑ j : Offset k,
      tc H dataAt (univ.image (fun i => guardAt i (s i))) (pos s j.val)) /
    ((Fintype.card (Row k → Offset k) : ℝ) * width k)

private theorem charge_to_participants (H : Finset (Participant k) → ℝ)
    (w : Participant k → ℝ) (hw : ∀ x, 0 ≤ w x) (hsingle : ∀ x, H {x} ≤ w x) :
    (∑ i : Row k, ((∑ c ∈ range (2 * width k), H {dataAt i c}) +
      ∑ x : Offset k, H {guardAt i x})) ≤ ∑ x, w x := by
  rw [sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun c => H {dataAt i c})]
    exact sum_le_sum fun c _ => by rw [dataAt_val]; exact hsingle _
  · apply le_add_of_le_of_nonneg
    · exact sum_le_sum fun i _ => sum_le_sum fun x _ => hsingle _
    · exact sum_nonneg fun x _ => hw _

/-- Unnormalized estimate (13) with the denominator L². -/
theorem average_le_total (H : Finset (Participant k) → ℝ) (w : Participant k → ℝ)
    (hmono : Monotone H)
    (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (hzero : H ∅ = 0) (hsingle : ∀ x, H {x} ≤ w x) :
    average H ≤ (∑ x, w x) / (width k : ℝ) ^ 2 := by
  have hw (x : Participant k) : 0 ≤ w x :=
    hzero.ge.trans ((hmono (empty_subset _)).trans (hsingle x))
  unfold average
  have hsum (s : Row k → Offset k) := Fin.sum_univ_eq_sum_range
    (fun j => tc H dataAt (univ.image (fun i => guardAt i (s i))) (pos s j)) (width k)
  simp_rw [hsum]
  exact (total_correlation_budget hmono hsub hzero (width k) (width_positive k)
    dataAt guardAt).trans (div_le_div_of_nonneg_right
      (charge_to_participants H w hw hsingle) (sq_nonneg _))

/-- Bound for the common prefix profile at b = 4k and N = 30kL. -/
theorem average_le (H : Finset (Participant k) → ℝ) (w : Participant k → ℝ) (C : ℝ)
    (hmono : Monotone H)
    (hsub : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (hzero : H ∅ = 0) (hsingle : ∀ x, H {x} ≤ w x)
    (hcost : (∑ x, w x) ≤ C * (blockSize k : ℝ) ^ 2) :
    average H ≤ (225/4 : ℝ) * C * (4 * (k : ℝ)) ^ 2 := by
  refine (average_le_total H w hmono hsub hzero hsingle).trans ?_
  have hw := width_positive k
  have hb : blockSize k = 30 * k * width k := by
    unfold blockSize width choices rows
    rw [show 12 * k = 4 * k * 3 by omega, Nat.pow_mul 2 (4 * k) 3]
  apply (div_le_iff₀ (by positivity)).2
  refine hcost.trans_eq ?_
  rw [hb]
  push_cast
  ring

end UniversalClique.PhysicalBudget
