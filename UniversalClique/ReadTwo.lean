module

public import UniversalClique.KLPacking
public import UniversalClique.Overlap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Products of tests of a finite family of independent draws

Step 1 of the two-branch argument. If each draw can affect at most two
tests, repeatedly apply Cauchy–Schwarz in one coordinate. In the last
theorem the draws are the edge kernels given the vertices. The remaining
hypotheses on vertices express independence of the local vertex records and
locality of each block's conditional law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ReadTwo

open Finset
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype A]

private theorem weighted_cs (p f g : A → ℝ) (hp : ∀ a, 0 ≤ p a) :
    (∑ a, p a * (f a * g a)) ≤
      Real.sqrt (∑ a, p a * (f a) ^ 2) * Real.sqrt (∑ a, p a * (g a) ^ 2) := by
  have hf (a : A) (_ : a ∈ univ) := mul_nonneg (hp a) (sq_nonneg (f a))
  have hg (a : A) (_ : a ∈ univ) := mul_nonneg (hp a) (sq_nonneg (g a))
  rw [← Real.sqrt_mul (sum_nonneg hf)]
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ hf hg
  intro a _
  exact le_of_eq (by ring)

private theorem one_draw (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (f : I → A → ℝ) (s : Finset I) (hs : s.card ≤ 2)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hfix : ∀ i ∉ s, ∀ a, f i a = b i) :
    (∑ a, p a * ∏ i, f i a) ≤ ∏ i, Real.sqrt (∑ a, p a * f i a ^ 2) := by
  let z := fun i => Real.sqrt (∑ a, p a * f i a ^ 2)
  have hz (i : I) (hi : i ∉ s) : z i = b i := by
    simp only [z, hfix i hi, ← sum_mul, hp1, one_mul, Real.sqrt_sq (hb i)]
  have hlocal : (∑ a, p a * ∏ i ∈ s, f i a) ≤ ∏ i ∈ s, z i := by
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
    · rw [card_eq_zero.mp h]
      simp [hp1]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simpa [z, hp1] using weighted_cs p (f i) (fun _ => 1) hp
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
      simpa [z, hij] using weighted_cs p (f i) (f j) hp
  have hwhole (a : A) : (∏ i, f i a) = (∏ i ∈ univ \ s, b i) * ∏ i ∈ s, f i a := by
    rw [← prod_sdiff (subset_univ s) (f := fun i => f i a)]
    congr 1
    exact prod_congr rfl fun i hi => hfix i (mem_sdiff.mp hi).2 a
  change _ ≤ ∏ i, z i
  rw [← prod_sdiff (subset_univ s) (f := z)]
  have hbz : (∏ i ∈ univ \ s, z i) = ∏ i ∈ univ \ s, b i :=
    prod_congr rfl fun i hi => hz i (mem_sdiff.mp hi).2
  rw [hbz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlocal (prod_nonneg fun i _ => hb i))
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hwhole, mul_left_comm]

/-- Successively integrate the listed coordinates. Unlisted coordinates
keep their supplied values. -/
def integrate (p : E → A → ℝ) : List E → ((E → A) → ℝ) → (E → A) → ℝ
  | [], f, x => f x
  | e :: es, f, x => integrate p es (fun y => ∑ a, p e a * f (Function.update y e a)) x

theorem mono (p : E → A → ℝ) (hp : ∀ e a, 0 ≤ p e a) (l : List E)
    (f g : (E → A) → ℝ) (h : ∀ x, f x ≤ g x) (x : E → A) :
    integrate p l f x ≤ integrate p l g x := by
  induction l generalizing f g with
  | nil => exact h x
  | cons e es ih =>
    apply ih
    exact fun _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (hp e a)

/-- A coordinate may occur in any two factors. Which two may vary with
the coordinate, without any assumption on overlaps between tests. -/
theorem product_le (p : E → A → ℝ) (hp : ∀ e a, 0 ≤ p e a) (hp1 : ∀ e, ∑ a, p e a = 1)
    (l : List E) (f : I → (E → A) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hr : ∀ e, ∃ s : Finset I, s.card ≤ 2 ∧
      ∀ i ∉ s, ∀ x a, f i (Function.update x e a) = f i x) (x : E → A) :
    integrate p l (fun y => ∏ i, f i y) x ≤
      ∏ i, Real.sqrt (integrate p l (fun y => f i y ^ 2) x) := by
  induction l generalizing f with
  | nil => simp [integrate, Real.sqrt_sq (hf _ _)]
  | cons e es ih =>
    let q (i : I) (y : E → A) := ∑ a, p e a * (f i (Function.update y e a)) ^ 2
    let g (i : I) (y : E → A) := Real.sqrt (q i y)
    have hg (i : I) (y : E → A) : 0 ≤ g i y := Real.sqrt_nonneg _
    have hgr (d : E) : ∃ s : Finset I, s.card ≤ 2 ∧
        ∀ i ∉ s, ∀ y a, g i (Function.update y d a) = g i y := by
      obtain ⟨s, hs, hfix⟩ := hr d
      refine ⟨s, hs, fun i hi y a => ?_⟩
      unfold g q
      congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases h : d = e
      · subst d
        rw [Function.update_idem]
      · rw [Function.update_comm h, hfix i hi]
    have hsquare (i : I) (y : E → A) : (g i y) ^ 2 = q i y :=
      Real.sq_sqrt (sum_nonneg fun a _ => mul_nonneg (hp e a) (sq_nonneg _))
    have hmain := ih g hg hgr
    simp only [hsquare] at hmain
    refine le_trans ?_ hmain
    rw [integrate]
    apply mono p hp
    intro y
    obtain ⟨s, hs, hfix⟩ := hr e
    exact one_draw (p e) (hp e) (hp1 e) (fun i a => f i (Function.update y e a))
      s hs (fun i => f i y) (fun i => hf i y) (fun i hi a => hfix i hi y a)

variable {Ω V B W : Type*} [Fintype Ω] [Fintype V]

/-- Draw the vertex configuration v, then independently draw the listed
edges and map the result into the outcome space. The record visible to
block i is obs i. Its law given the vertices must depend only on π i v.
The local vertex records across the blocks are independent. -/
theorem productBound_two (p : Ω → ℝ) (obs : I → Ω → W)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw_sum : ∑ v, w v = 1) (π : I → V → B)
    (k : V → E → A → ℝ) (hk : ∀ v e a, 0 ≤ k v e a)
    (hk1 : ∀ v e, ∑ a, k v e a = 1)
    (l : List E) (x : E → A) (draw : V → (E → A) → Ω)
    (hlaw : ∀ t : Ω → ℝ, (∑ ω, p ω * t ω) =
      ∑ v, w v * integrate (k v) l (fun y => t (draw v y)) x)
    (hread : ∀ v e, ∃ s : Finset I, s.card ≤ 2 ∧
      ∀ i ∉ s, ∀ y a, obs i (draw v (Function.update y e a)) = obs i (draw v y))
    (hloc : ∀ (i : I) (t : W → ℝ), ∃ h : B → ℝ, ∀ v,
      integrate (k v) l (fun y => t (obs i (draw v y))) x = h (π i v))
    (hind : ∀ h : I → B → ℝ, (∑ v, w v * ∏ i, h i (π i v)) =
      ∏ i, ∑ v, w v * h i (π i v)) :
    RelativeEntropy.ProductBound p obs 2 := by
  intro g hg hnorm
  choose h hh using fun i => hloc i (fun z => g i z ^ 2)
  have hsq (i : I) : ∑ v, w v * h i (π i v) = 1 := by
    have ht := hlaw (fun ω => g i (obs i ω) ^ 2)
    simp only [hh i] at ht
    rw [← ht]
    simpa only [Real.rpow_two] using hnorm i
  have hrms (i : I) : ∑ v, w v * Real.sqrt (h i (π i v)) ≤ 1 := by
    have hpos (v : V) : 0 ≤ h i (π i v) := by
      rw [← hh i]
      suffices h : ∀ (l : List E) (t : (E → A) → ℝ), (∀ y, 0 ≤ t y) →
          0 ≤ integrate (k v) l t x from h l _ (fun y => sq_nonneg _)
      intro es
      induction es with
      | nil => exact fun t ht => ht x
      | cons e es ih =>
        intro t ht
        rw [integrate]
        exact ih _ fun y => sum_nonneg fun a _ => mul_nonneg (hk v e a) (ht _)
    have hb := Overlap.square_mean_le w (fun v => Real.sqrt (h i (π i v))) hw hw_sum
    simp only [Real.sq_sqrt (hpos _), hsq i] at hb
    exact (Real.le_sqrt_of_sq_le hb).trans_eq Real.sqrt_one
  rw [hlaw (fun ω => ∏ i, g i (obs i ω))]
  calc
    _ ≤ ∑ v, w v * ∏ i, Real.sqrt (h i (π i v)) := by
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hw v)
      have htest := product_le (k v) (hk v) (hk1 v) l
        (fun i y => g i (obs i (draw v y))) (fun i y => hg i _) (by
          intro e
          obtain ⟨s, hs, hfix⟩ := hread v e
          exact ⟨s, hs, fun i hi y a => congrArg (g i) (hfix i hi y a)⟩) x
      simpa only [hh] using htest
    _ = ∏ i, ∑ v, w v * Real.sqrt (h i (π i v)) :=
      hind (fun i b => Real.sqrt (h i b))
    _ ≤ 1 := prod_le_one₀
      (fun i _ => sum_nonneg fun v _ => mul_nonneg (hw v) (Real.sqrt_nonneg _))
      (fun i _ => hrms i)

end UniversalClique.ReadTwo

end
