module

public import UniversalClique.ArmProduct
public import UniversalClique.HistoryColumns

/-!
# Disjoint pairs of columns under a product law

Condition on the history summary and keep the reference columns only.
Resampling two coordinates leaves the full product law unchanged. Apply
this to one pair at a time to factor tests on arbitrary disjoint pairs.
This gives both the pair law and the packing inequality from a single
assumption about the conditional distribution of the full column array.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.IndependentColumns

open Finset

variable {I Y S : Type} [Fintype I] [DecidableEq I] [Fintype Y]
  {p : I → Y → ℝ} (hp : ∀ i, ∑ y, p i y = 1)

include hp

private theorem resample (i : I) (f : (I → Y) → ℝ) :
    (∑ x : I → Y, (∏ j, p j (x j)) * f x) =
      ∑ y, p i y * ∑ x : I → Y, (∏ j, p j (x j)) * f (Function.update x i y) := by
  have h := ArmProduct.resample (p := fun _ : Unit => p) (fun _ => 1)
    (fun _ => hp) i (fun z => f z.2)
  rw [Fintype.sum_prod_type] at h
  simpa [ArmProduct.site] using h

/-- A pair of distinct coordinates separates from any test which does
not depend on those two coordinates. -/
theorem split_pair {i k : I} (hne : i ≠ k) (g : Y × Y → ℝ) (t : (I → Y) → ℝ)
    (hi : ∀ x y, t (Function.update x i y) = t x)
    (hk : ∀ x y, t (Function.update x k y) = t x) :
    (∑ x : I → Y, (∏ j, p j (x j)) * (g (x i, x k) * t x)) =
      (∑ z : Y × Y, (p i z.1 * p k z.2) * g z) *
        ∑ x : I → Y, (∏ j, p j (x j)) * t x := by
  rw [resample hp i (fun x => g (x i, x k) * t x), Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [hi, Function.update_self, Function.update_of_ne hne.symm]
  rw [resample hp k (fun x => g (a, x k) * t x), mul_sum, sum_mul]
  apply sum_congr rfl
  intro b _
  simp only [hk, Function.update_self, mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem pair {i k : I} (hne : i ≠ k) (g : Y × Y → ℝ) :
    (∑ x : I → Y, (∏ j, p j (x j)) * g (x i, x k)) =
      ∑ z : Y × Y, (p i z.1 * p k z.2) * g z := by
  have hnorm := ArmProduct.prod_sum (p := fun _ : Unit => p) (fun _ => hp) ()
  simpa only [mul_one, hnorm] using
    split_pair hp hne g (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Any packing of ordered pairs is allowed, including the empty packing. -/
theorem factor (e : (S × Bool) ↪ I) (g : S → Y × Y → ℝ) (s : Finset S) :
    (∑ x : I → Y, (∏ j, p j (x j)) *
      ∏ a ∈ s, g a (x (e (a,false)), x (e (a,true)))) =
      ∏ a ∈ s, ∑ z : Y × Y, (p (e (a,false)) z.1 * p (e (a,true)) z.2) * g a z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mul_one]
    exact ArmProduct.prod_sum (p := fun _ : Unit => p) (fun _ => hp) ()
  | @insert a s han ih =>
    simp only [prod_insert han]
    let t := fun x : I → Y => ∏ b ∈ s, g b (x (e (b,false)), x (e (b,true)))
    have ht (d : Bool) (x : I → Y) (y : Y) : t (Function.update x (e (a,d)) y) = t x := by
      apply prod_congr rfl
      intro b hb
      have h (u : Bool) : e (b,u) ≠ e (a,d) := by
        intro he
        have hba : b = a := congrArg Prod.fst (e.injective he)
        exact han (hba ▸ hb)
      rw [Function.update_of_ne (h false), Function.update_of_ne (h true)]
    have hne : e (a,false) ≠ e (a,true) := fun h => Bool.false_ne_true
      (congrArg Prod.snd (e.injective h))
    rw [← ih]
    exact split_pair hp hne (g a) t (ht false) (ht true)

end UniversalClique.IndependentColumns

namespace UniversalClique.Disjoint.External

open RelativeEntropy HistoryChain
open scoped Classical

variable {J I V H T F A L : Type} [Fintype H] [Fintype F] [Fintype A] [Fintype L]
  [DecidableEq F] [Fintype I] [DecidableEq I] (b : External J I V H T F A L)

/-- At any possible summary the entire reference array has independent
columns with the prescribed laws. There is no condition on the array
under the actual history law. -/
def ProductColumns (j : J) (ρ : H → ℝ) : Prop :=
  ∀ t, 0 < marginal ρ (b.summary j) t → ∀ g : (I → F → A) → ℝ,
    (∑ h, given ρ (b.summary j) id t h * g (fun i => b.column j i h)) =
      ∑ y : I → F → A, (∏ i, BankKernel.near (b.p j i) t (y i)) * g y

/-- Integrate out all columns except the two being tested. -/
theorem column_pair (j : J) (ρ : H → ℝ) (hprod : b.ProductColumns j ρ)
    (t : T) (ht : 0 < marginal ρ (b.summary j) t) (i k : I) (hne : i ≠ k)
    (g : (F → A) × (F → A) → ℝ) :
    (∑ h, given ρ (b.summary j) id t h * g (b.observed j i k h)) =
      ∑ z, b.reference j i k t z * g z := by
  refine (hprod t ht (fun x => g (x i, x k))).trans ?_
  exact IndependentColumns.pair (p := fun a => BankKernel.near (b.p j a) t)
    (fun a => BankKernel.near_sum (b.valid j a) t) hne g

/-- The prescribed pair law and the test bound of exponent one on every
packing both follow from the full conditional product identity. -/
theorem columnLaw_of_product (j : J) (ρ : H → ℝ) (hn : ∀ h, 0 ≤ ρ h) (hnorm : ∑ h, ρ h = 1)
    (hd : ∀ h, 0 < b.hist j h → 0 < ρ h) (hprod : b.ProductColumns j ρ) :
    b.ColumnLaw j ρ := by
  refine ⟨hn, hnorm, hd, ?_, ?_⟩
  · intro t ht i k hne
    have hm := marginal_given (b.summary j) id ρ (b.observed j i k) t
    simp only [Function.comp_id] at hm
    rw [← hm]
    funext y
    have he := b.column_pair j ρ hprod t ht i k hne (fun z => if z = y then 1 else 0)
    rw [← marginal_sum (given ρ (b.summary j) id t) (b.observed j i k)
      (fun z => if z = y then 1 else 0)] at he
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using he
  · intro t ht e
    apply productBound_one
    intro g
    refine (hprod t ht (fun x => ∏ a, g a (x (e (a,false)), x (e (a,true))))).trans ?_
    rw [IndependentColumns.factor (p := fun a => BankKernel.near (b.p j a) t)
      (fun a => BankKernel.near_sum (b.valid j a) t) e g Finset.univ]
    apply Finset.prod_congr rfl
    intro a _
    have hne : e (a,false) ≠ e (a,true) := fun h => Bool.false_ne_true
      (congrArg Prod.snd (e.injective h))
    exact (b.column_pair j ρ hprod t ht _ _ hne (g a)).symm

end UniversalClique.Disjoint.External

end
