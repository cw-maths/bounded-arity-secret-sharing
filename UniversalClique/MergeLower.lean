module

public import UniversalClique.Pool

/-!
# From retained one-site overlap to a two-site test

Section 1, Step 4. J records the partition and length, A and B the two
histories (including the selected sets), I the tested pool, X a site
record, V its vertex, L an arm, and Z a pair record. We sample the histories
independently given J. The experiment explicitly multiplies the two updates
of a common singleton reference. Its pair laws are constrained separately.

We sum over ordered distinct pairs before dividing by their count. This
keeps the loss from the missing diagonal explicit.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open Overlap ArmEnergy

/-- Data for one branch before sampling the tested sites. -/
structure Branch (J A I X : Type) where
  hist : J → A → ℝ
  update : J → I → A → X → ℝ
  tilt : J → I → A → X → ℝ

/-- A fixed pair of histories, including the choice common to both. -/
abbrev Context (J A B : Type) := J × A × B

structure Experiment (J A B I X V L Z : Type) where
  w : J → ℝ
  first : Branch J A I X
  second : Branch J B I X
  base : J → I → X → ℝ
  vertex : J → I → X → V
  arm : J → I → I → X → L
  pair : Context J A B → I → I → Z → ℝ
  left : Context J A B → I → I → Z → X
  right : Context J A B → I → I → Z → X

namespace Experiment

variable {J A B I X V L Z : Type} (m : Experiment J A B I X V L Z)

def weight (h : Context J A B) : ℝ :=
  m.w h.1 * (m.first.hist h.1 h.2.1 * m.second.hist h.1 h.2.2)

def site (h : Context J A B) (i : I) (x : X) : ℝ :=
  m.base h.1 i x * m.first.update h.1 i h.2.1 x * m.second.update h.1 i h.2.2 x

def test (h : Context J A B) (i : I) (x : X) : ℝ :=
  m.first.tilt h.1 i h.2.1 x * m.second.tilt h.1 i h.2.2 x

variable [Fintype J] [Fintype A] [Fintype B] [Fintype X] [Fintype Z]

/-- A common lower bound on how much mass the two retained laws share
will be needed only after averaging over j and the tested site i. -/
def overlap (j : J) (i : I) : ℝ :=
  common
    (fun x => m.base j i x * retained (m.first.hist j) (m.first.update j i) (m.first.tilt j i) x)
    (fun x => m.base j i x * retained (m.second.hist j) (m.second.update j i) (m.second.tilt j i) x)

/-- Total expected weight in the pool at the chosen histories. -/
def total [Fintype I] (h : Context J A B) : ℝ := ∑ i, ∑ x, m.site h i x * m.test h i x

/-- The two updates must produce actual probability measures. Independence
of arms is required under the updated singleton law, and the coupling
conditions refer only to distinct tested sites. -/
structure Valid (K : ℝ) : Prop where
  w_nn : ∀ j, 0 ≤ m.w j
  w_sum : ∑ j, m.w j = 1
  h₀ : ∀ j a, 0 ≤ m.first.hist j a
  h₁ : ∀ j b, 0 ≤ m.second.hist j b
  sum₀ : ∀ j, ∑ a, m.first.hist j a = 1
  sum₁ : ∀ j, ∑ b, m.second.hist j b = 1
  base_nn : ∀ j i x, 0 ≤ m.base j i x
  base_sum : ∀ j i, ∑ x, m.base j i x = 1
  r₀ : ∀ j i a x, 0 ≤ m.first.update j i a x
  r₁ : ∀ j i b x, 0 ≤ m.second.update j i b x
  f₀ : ∀ j i a x, 0 ≤ m.first.tilt j i a x ∧ m.first.tilt j i a x ≤ K
  f₁ : ∀ j i b x, 0 ≤ m.second.tilt j i b x ∧ m.second.tilt j i b x ≤ K
  site_sum : ∀ h i, ∑ x, m.site h i x = 1
  arms : ∀ h i, IndependentArms (m.site h i) (m.vertex h.1 i) (m.arm h.1 i)
  coupling : ∀ h i k, i ≠ k → PairLaw.Coupling (m.site h i) (m.site h k)
    (m.vertex h.1 i) (m.vertex h.1 k) (m.arm h.1 i k) (m.arm h.1 k i)
    (m.pair h i k) (m.left h i k) (m.right h i k)

variable {m} {K : ℝ} (v : m.Valid K)
include v

theorem weight_nn (h : Context J A B) : 0 ≤ m.weight h :=
  mul_nonneg (v.w_nn _) (mul_nonneg (v.h₀ _ _) (v.h₁ _ _))

theorem weight_sum : ∑ h, m.weight h = 1 := by
  simp only [Fintype.sum_prod_type, weight, ← Finset.mul_sum, v.sum₁, mul_one, v.sum₀, v.w_sum]

theorem site_nn (h : Context J A B) (i : I) (x : X) : 0 ≤ m.site h i x :=
  mul_nonneg (mul_nonneg (v.base_nn _ _ _) (v.r₀ _ _ _ _)) (v.r₁ _ _ _ _)

omit v in
theorem product_bound {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ K) (hb : 0 ≤ b ∧ b ≤ K) :
    0 ≤ a * b ∧ a * b ≤ K ^ 2 := by
  rw [pow_two]
  exact ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

theorem test_sq (h : Context J A B) (i : I) (x : X) : m.test h i x ^ 2 ≤ K ^ 4 := by
  have ht : 0 ≤ m.test h i x ∧ m.test h i x ≤ K ^ 2 :=
    product_bound (v.f₀ _ _ _ _) (v.f₁ _ _ _ _)
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two (m.test h i x), pow_two (K ^ 2)]
  exact mul_le_mul ht.2 ht.2 ht.1 (sq_nonneg _)

/-- At a fixed site, independent history draws convert retained overlap
to a lower bound on the expectation of the product tilt. -/
theorem site_overlap (j : J) (i : I) :
    m.overlap j i ^ 2 ≤ ∑ a, ∑ b, m.first.hist j a * m.second.hist j b *
      (∑ x, m.site (j, a, b) i x * m.test (j, a, b) i x) := by
  refine (common_sq_le_merged (m.base j i) (m.first.hist j) (m.second.hist j)
    (m.first.update j i) (m.first.tilt j i) (m.second.update j i) (m.second.tilt j i)
    (v.base_nn j i) (v.base_sum j i) ?_ ?_).trans_eq ?_
  · exact fun x => Finset.sum_nonneg fun a _ =>
      mul_nonneg (v.h₀ j a) (mul_nonneg (v.r₀ j i a x) (v.f₀ j i a x).1)
  · exact fun x => Finset.sum_nonneg fun b _ =>
      mul_nonneg (v.h₁ j b) (mul_nonneg (v.r₁ j i b x) (v.f₁ j i b x).1)
  · simp only [merged, site, test, Finset.mul_sum, mul_assoc]

/-- The first use of convexity. No lower bound for an individual history
or site is assumed. The threshold t allows imperfect singleton privacy. -/
theorem total_lower [Fintype I] (t : ℝ) (ht : 0 ≤ t)
    (ho : (Fintype.card I : ℝ) * t ≤ ∑ j, m.w j * ∑ i, m.overlap j i) :
    (Fintype.card I : ℝ) * t ^ 2 ≤ ∑ h, m.weight h * m.total h := by
  have hl : (∑ j, m.w j * ∑ i, (2 * t * m.overlap j i - t ^ 2)) ≤
      ∑ h, m.weight h * m.total h := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    simp only [Fintype.sum_prod_type, weight, total, mul_assoc, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (v.w_nn j)
    refine le_trans (Finset.sum_le_sum fun i _ =>
      le_trans (show 2 * (t * m.overlap j i) - t ^ 2 ≤ m.overlap j i ^ 2 by
        nlinarith only [sq_nonneg (m.overlap j i - t)]) (site_overlap v j i)) ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc, le_refl]
  refine le_trans ?_ hl
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub, mul_left_comm (m.w _) (2 * t), ← Finset.sum_mul, v.w_sum]
  nlinarith only [mul_le_mul_of_nonneg_left ho ht]

variable [Fintype I] [DecidableEq I]

/-- The pair statistic summed over the pool for one choice of histories. -/
def pairSum (m : Experiment J A B I X V L Z) (h : Context J A B) : ℝ :=
  ∑ i, ∑ k, if i = k then 0 else ∑ z, m.pair h i k z *
    (m.test h i (m.left h i k z) * m.test h k (m.right h i k z))

/-- The second use of convexity. The losses are at most n K⁴ for the
diagonal and n K⁴ for the deviation due to the shared edge. -/
theorem pair_lower [Fintype V] [Fintype L] (t : ℝ) (ht : 0 ≤ t)
    (ho : (Fintype.card I : ℝ) * t ≤ ∑ j, m.w j * ∑ i, m.overlap j i) :
    ((Fintype.card I : ℝ) * t ^ 2) ^ 2 - (Fintype.card I : ℝ) * (K ^ 4 + K ^ 4) ≤
      ∑ h, m.weight h * m.pairSum h := by
  have hmean := total_lower v t ht ho
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (sq_nonneg t)
  have hs := (pow_le_pow_left₀ hz hmean 2).trans
    (square_mean_le m.weight m.total (weight_nn v) (weight_sum v))
  have he (h : Context J A B) :
      m.total h ^ 2 - (Fintype.card I : ℝ) * (K ^ 4 + K ^ 4) ≤ m.pairSum h :=
    Pool.distinct_lower (m.site h) (m.test h) (m.vertex h.1) (m.arm h.1)
      (m.pair h) (m.left h) (m.right h) (site_nn v h) (v.site_sum h)
      (v.arms h) (v.coupling h) K (test_sq v h)
  have hg := Finset.sum_le_sum (s := Finset.univ) fun h _ =>
    mul_le_mul_of_nonneg_left (he h) (weight_nn v h)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum v, one_mul] at hg
  exact (sub_le_sub hs le_rfl).trans hg

end Experiment
end UniversalClique.Merge
