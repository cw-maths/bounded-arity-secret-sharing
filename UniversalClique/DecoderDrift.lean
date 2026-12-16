module

public import UniversalClique.KernelCompose
public import UniversalClique.KernelRefinement

/-!
# Exceptional inputs for coarsening a family of decoder kernels

Use prediction energy on the product experiment. Any intermediate
observation between the two endpoints is allowed, as is any stochastic
completion of the conditional laws on unobserved inputs. The test for
one index is readable from that index's fine observation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset MergeUpper
open scoped Classical

variable {Ω A H L U J : Type} [Fintype Ω] [Fintype A]
  (p : Ω → ℝ)

/-- A total stochastic version of a finite conditional distribution. -/
structure Version (x : Ω → A) (h : Ω → H) (g : H → A → ℝ) : Prop where
  agrees : ∀ z, 0 < p z → g (h z) = kernel p x h z
  nn : ∀ b a, 0 ≤ g b a
  norm : ∀ b, ∑ a, g b a = 1

theorem version_exists [Nonempty A] (hp : ∀ z, 0 ≤ p z) (x : Ω → A) (h : Ω → H) :
    ∃ g, Version p x h g := by
  obtain ⟨g,he,hn,hs⟩ := completion p h (kernel p x h)
    (fun z w e => funext fun a => reads_pred p (atom x a) h z w e)
    (fun z _ a => (kernel_bound p x h hp z a).1) (kernel_sum p x h hp)
  exact ⟨g,he,hn,hs⟩

variable (h : J → Ω → H) (l : J → Ω → L)
  (g : J → H → A → ℝ) (r : J → L → A → ℝ) (τ : ℝ)

def drift (i : J) (z : Ω) := tv (r i (l i z)) (g i (h i z))

def driftTest (z : Ω) : ℝ := if ∃ i, τ < drift h l g r i z then 1 else 0

omit [Fintype Ω] in
theorem drift_reads (i : J) (hr : Reads (l i) (h i)) :
    Reads (l i) (fun z => τ < drift h l g r i z) := by
  intro z w he
  simp only [drift]
  rw [he,hr z w he]

omit [Fintype Ω] in
theorem driftTest_bounds (z : Ω) : 0 ≤ driftTest h l g r τ z ∧ driftTest h l g r τ z ≤ 1 := by
  unfold driftTest
  split <;> simp

variable [Fintype J]

theorem driftTest_mean (x : J → Ω → A) (u : J → Ω → U)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hg : ∀ i, Version p (x i) (h i) (g i)) (hr : ∀ i, Version p (x i) (l i) (r i))
    (hl : ∀ i, Reads (l i) (h i)) (hu : ∀ i, Reads (u i) (l i))
    {η : ℝ} (hen : ∀ i a, Real.sqrt (energy p (atom (x i) a) (u i) -
      energy p (atom (x i) a) (h i)) ≤ η) :
    τ * (∑ z, p z * driftTest h l g r τ z) ≤ (Fintype.card (J × A) : ℝ) * η := by
  have one (i : J) (a : A) :
      (∑ z, p z * |r i (l i z) a - g i (h i z) a|) ≤ η := by
    have hle : energy p (atom (x i) a) (l i) ≤ energy p (atom (x i) a) (u i) := by
      rw [← sub_nonneg,← step _ _ _ _ hp (hu i)]
      exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
    refine le_trans ?_ ((Real.sqrt_le_sqrt (sub_le_sub hle le_rfl)).trans (hen i a))
    apply Real.le_sqrt_of_sq_le
    refine (Overlap.square_mean_le p _ hp hp1).trans_eq ?_
    rw [← step _ _ _ _ hp (hl i)]
    refine sum_congr rfl fun z _ => ?_
    rcases (hp z).eq_or_lt with hz|hz
    · simp [← hz]
    rw [(hr i).agrees z hz,(hg i).agrees z hz,sq_abs]
    rfl
  let t (z : Ω) (j : J × A) := |r j.1 (l j.1 z) j.2 - g j.1 (h j.1 z) j.2|
  have hpt (z : Ω) : τ * driftTest h l g r τ z ≤ ∑ j, t z j := by
    unfold driftTest
    split
    · next hex =>
      obtain ⟨i,hi⟩ := hex
      rw [mul_one,Fintype.sum_prod_type]
      refine hi.le.trans (le_trans ?_ (single_le_sum
        (f := fun j => ∑ a, t z (j,a)) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i)))
      exact half_le_self (sum_nonneg fun _ _ => abs_nonneg _)
    rw [mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  rw [mul_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine le_trans (b := ∑ z, ∑ j, p z * t z j) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hpt z) (hp z)
  rw [sum_comm]
  exact sum_le_sum fun j _ => one j.1 j.2

end UniversalClique.FiniteScore
