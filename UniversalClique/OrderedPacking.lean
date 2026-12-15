module

public import UniversalClique.KLPacking
public import UniversalClique.ClippingLoss
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

/-!
# Packing ordered pairs of columns

Permuting a fixed packing of disjoint pairs puts the uniform law on
ordered distinct indices at every position. This identifies the average
pair divergence in the discarded-column step, including when the number
of columns is odd. No symmetry of the cost on ordered pairs is required.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.OrderedPacking

open Finset RelativeEntropy

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Total over the ordered distinct pairs. -/
def total (f : I → I → ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else f i j

private theorem total_const (a : ℝ) :
    total (I := I) (fun _ _ => a) =
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * a := by
  have h (i j : I) : (if i = j then 0 else a) = a - (if i = j then a else 0) := by
    split <;> simp
  simp only [total, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  ring

private theorem total_perm (f : I → I → ℝ) (π : Equiv.Perm I) :
    total (fun i j => f (π i) (π j)) = total f := by
  unfold total
  refine Fintype.sum_equiv π _ _ fun i => Fintype.sum_equiv π _ _ fun j => ?_
  simp only [π.injective.eq_iff]

private theorem total_sum {T : Type} [Fintype T] (f : T → I → I → ℝ) :
    total (fun i j => ∑ t, f t i j) = ∑ t, total (f t) := by
  unfold total
  rw [sum_comm (f := fun t i => ∑ j, if i = j then 0 else f t i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun t j => if i = j then 0 else f t i j)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

private theorem perm_sum_eq (f : I → I → ℝ) {i j a b : I} (hi : i ≠ j) (ha : a ≠ b) :
    (∑ π : Equiv.Perm I, f (π i) (π j)) = ∑ π : Equiv.Perm I, f (π a) (π b) := by
  let τ := Equiv.swap a i
  have ht : τ a = i := Equiv.swap_apply_left _ _
  have hne : i ≠ τ b := ht ▸ τ.injective.ne ha
  let σ := τ.trans (Equiv.swap (τ b) j)
  have hsa : σ a = i := by
    rw [show σ a = Equiv.swap (τ b) j (τ a) from rfl, ht]
    exact Equiv.swap_apply_of_ne_of_ne hne hi
  have hsb : σ b = j := Equiv.swap_apply_left _ _
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  change f (π i) (π j) = f (π (σ a)) (π (σ b))
  rw [hsa, hsb]

/-- A fixed pair in a random permutation has the uniform ordered-pair mean. -/
theorem perm_sum (f : I → I → ℝ) (hm : 2 ≤ Fintype.card I) {i j : I} (hi : i ≠ j) :
    (∑ π : Equiv.Perm I, f (π i) (π j)) = (Fintype.card (Equiv.Perm I) : ℝ) *
      (total f / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1))) := by
  let s := ∑ π : Equiv.Perm I, f (π i) (π j)
  have ht : total (I := I) (fun _ _ => s) =
      total (fun a b => ∑ π : Equiv.Perm I, f (π a) (π b)) := by
    unfold total
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h : a = b
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact perm_sum_eq f hi h
  rw [total_const, total_sum (fun π : Equiv.Perm I => fun a b => f (π a) (π b))] at ht
  simp only [total_perm, sum_const, card_univ, nsmul_eq_mul] at ht
  have hm' : (1 : ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I by omega)
  rw [← mul_div_assoc, eq_div_iff (mul_pos (zero_lt_one.trans hm') (sub_pos.mpr hm')).ne',
    mul_comm]
  exact ht

/-- A common packing budget bounds the ordered-pair mean for any
nonnegative cost. -/
theorem ordered_bound (f : I → I → ℝ) (T : ℝ) (hm : 2 ≤ Fintype.card I)
    (hf : ∀ i j, 0 ≤ f i j)
    (hpack : ∀ e : (Fin (Fintype.card I / 2) × Bool) ↪ I,
      (∑ i, f (e (i,false)) (e (i,true))) ≤ T) :
    total f / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) ≤
      2 * T / ((Fintype.card I : ℝ) - 1) := by
  let n := Fintype.card I
  let M := total f / ((n : ℝ) * ((n : ℝ) - 1))
  let N := (Fintype.card (Equiv.Perm I) : ℝ)
  obtain ⟨e⟩ : Nonempty ((Fin (n / 2) × Bool) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.div_mul_le_self n 2)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Equiv.Perm I))
  have hsum : (↑(n / 2) : ℝ) * M ≤ T := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ _i : Fin (n / 2), N * M := by simp; ring
      _ = ∑ i : Fin (n / 2), ∑ π : Equiv.Perm I,
          f (π (e (i,false))) (π (e (i,true))) := by
        refine sum_congr rfl fun i _ => ?_
        exact (perm_sum f hm (e.injective.ne (by simp))).symm
      _ ≤ ∑ _π : Equiv.Perm I, T := by
        rw [sum_comm]
        exact sum_le_sum fun π _ => hpack (e.trans π.toEmbedding)
      _ = _ := by simp [N]
  have hm' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hm)
  have hn : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hM : 0 ≤ M := by
    refine div_nonneg ?_ (mul_nonneg (by positivity) (sub_nonneg.mpr hm'.le))
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact le_rfl; exact hf i j]
  rw [le_div_iff₀ (sub_pos.mpr hm'), mul_comm]
  refine (mul_le_mul_of_nonneg_right hn hM).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Pair divergence under independent disjoint column blocks. -/
theorem pair_kl {Ω A : Type} [Fintype Ω] [Fintype A] {q p : Ω → ℝ}
    (column : I → Ω → A) (hm : 2 ≤ Fintype.card I)
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    (hprod : ∀ e : (Fin (Fintype.card I / 2) × Bool) ↪ I,
      ProductBound p (fun i ω => (column (e (i,false)) ω, column (e (i,true)) ω)) 1) :
    (∑ i, ∑ j, if i = j then 0 else kl (marginal q (fun ω => (column i ω, column j ω)))
      (marginal p (fun ω => (column i ω, column j ω)))) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) ≤
      2 * kl q p / ((Fintype.card I : ℝ) - 1) := by
  let obs i j ω := (column i ω, column j ω)
  refine ordered_bound (fun i j => kl (marginal q (obs i j)) (marginal p (obs i j)))
    (kl q p) hm ?_ ?_
  · intro i j
    refine kl_nonneg (marginal_nonneg hq _) (marginal_nonneg hp _) ?_ ?_ ?_
    · intro a ha
      exact lt_of_le_of_ne (marginal_nonneg hp _ _) fun h =>
        ha.ne' (marginal_zero_of_zero hq hp hdom _ _ h.symm)
    · simpa only [mul_one, hq1] using marginal_sum q (obs i j) (fun _ => 1)
    · simpa only [mul_one, hp1] using marginal_sum p (obs i j) (fun _ => 1)
  · intro e
    have hh := kl_packing _ zero_lt_one hq hp hdom hq1 (hprod e)
    rw [one_mul] at hh
    exact hh

end UniversalClique.OrderedPacking
end
