module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# The finite relative entropy identity for a tested pair

Section 1, Step 2, equation (2). Work at a fixed history. A single atom of
`Ω` specifies both increments and the pair label. An endpoint reads its
increment, and from that increment its vertex and its arm to the other site.

The theorem takes the likelihood factorization on the support of the branch
law as a hypothesis. It proves the additive KL identity, including the two
conditional arm costs, for genuine pushforwards of the joint mass functions.
Comparison.lean supplies the factorization and normalization for the
explicit comparison law under two reference hypotheses.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

open scoped Classical

variable {Ω W V A W' V' A' : Type*}

/-- A site reads its increment and two specified components of that increment. -/
structure Endpoint (Ω W V A : Type*) where
  observe : Ω → W
  vertex : W → V
  arm : W → A

noncomputable section

/-- Finite KL sum in nats. This formula represents KL for probability
masses with positive denominator on the numerator's support. -/
def kl [Fintype Ω] (q p : Ω → ℝ) : ℝ :=
  ∑ x, q x * Real.log (q x / p x)

variable [Fintype Ω]

/-- Marginal obtained by summing all masses in a fiber. -/
def marginal (q : Ω → ℝ) (f : Ω → W) (w : W) : ℝ :=
  ∑ x, if f x = w then q x else 0

theorem marginal_pos {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) {x : Ω}
    (hx : 0 < q x) (f : Ω → W) : 0 < marginal q f (f x) := by
  have h : (if f x = f x then q x else 0) ≤ marginal q f (f x) := by
    apply Finset.single_le_sum (f := fun y => if f y = f x then q y else 0)
    · intro y _
      split
      · exact hq y
      · exact le_rfl
    · exact Finset.mem_univ x
  exact hx.trans_le (by simpa using h)

theorem marginal_sum [Fintype W] (q : Ω → ℝ) (f : Ω → W) (g : W → ℝ) :
    ∑ w, marginal q f w * g w = ∑ x, q x * g (f x) := by
  simp only [marginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

namespace Endpoint

variable (i : Endpoint Ω W V A)

/-- Vertex and arm read from the same increment. -/
def va (x : Ω) : V × A := (i.vertex (i.observe x), i.arm (i.observe x))

/-- Conditional arm law. A null vertex is assigned zero, and its term
in the expectation with the same vertex law is zero. -/
def cond (q : Ω → ℝ) (v : V) (a : A) : ℝ :=
  marginal q i.va (v, a) / marginal q (i.vertex ∘ i.observe) v

def siteRatio (q p : Ω → ℝ) (x : Ω) : ℝ :=
  marginal q i.observe (i.observe x) / marginal p i.observe (i.observe x)

def armRatio (q p : Ω → ℝ) (x : Ω) : ℝ :=
  i.cond q (i.va x).1 (i.va x).2 / i.cond p (i.va x).1 (i.va x).2

/-- The one-site density change with the conditional arm change removed. -/
def weight (q p : Ω → ℝ) (x : Ω) : ℝ := i.siteRatio q p x / i.armRatio q p x

theorem cond_pos {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) {x : Ω}
    (hx : 0 < q x) : 0 < i.cond q (i.va x).1 (i.va x).2 :=
  div_pos (marginal_pos hq hx i.va) (marginal_pos hq hx (i.vertex ∘ i.observe))

theorem ratios_pos {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    {x : Ω} (hx : 0 < q x) (hpx : 0 < p x) :
    0 < i.siteRatio q p x ∧ 0 < i.armRatio q p x :=
  ⟨div_pos (marginal_pos hq hx i.observe) (marginal_pos hp hpx i.observe),
    div_pos (i.cond_pos hq hx) (i.cond_pos hp hpx)⟩

/-- Expected conditional relative entropy of the arm given the vertex. -/
def armCost [Fintype V] [Fintype A] (q p : Ω → ℝ) : ℝ :=
  ∑ v, marginal q (i.vertex ∘ i.observe) v * kl (i.cond q v) (i.cond p v)

/-- Regroup by vertex and arm. This also covers vertices of zero mass. -/
theorem armCost_eq [Fintype V] [Fintype A] {q : Ω → ℝ} (hq : ∀ x, 0 ≤ q x)
    (p : Ω → ℝ) :
    i.armCost q p = ∑ x, q x * Real.log (i.armRatio q p x) := by
  let g : V × A → ℝ := fun z => Real.log (i.cond q z.1 z.2 / i.cond p z.1 z.2)
  change i.armCost q p = ∑ x, q x * g (i.va x)
  rw [← marginal_sum q i.va g, Fintype.sum_prod_type]
  unfold armCost kl
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hmass : marginal q (i.vertex ∘ i.observe) v * i.cond q v a =
      marginal q i.va (v, a) := by
    unfold cond
    by_cases hv : marginal q (i.vertex ∘ i.observe) v = 0
    · have hle : marginal q i.va (v, a) ≤ marginal q (i.vertex ∘ i.observe) v := by
        apply Finset.sum_le_sum
        intro x _
        simp only [va, Prod.mk.injEq, Function.comp_apply]
        split_ifs with h h'
        · exact le_rfl
        · exact (h' h.1).elim
        · exact hq x
        · exact le_rfl
      have hnonneg : 0 ≤ marginal q i.va (v, a) := by
        apply Finset.sum_nonneg
        intro x _
        split
        · exact hq x
        · exact le_rfl
      rw [hv, zero_mul]
      exact le_antisymm hnonneg (hle.trans hv.le)
    · exact mul_div_cancel₀ _ hv
  rw [← mul_assoc, hmass]

theorem siteCost_eq [Fintype W] (q p : Ω → ℝ) :
    kl (marginal q i.observe) (marginal p i.observe) =
      ∑ x, q x * Real.log (i.siteRatio q p x) :=
  marginal_sum q i.observe (fun w =>
    Real.log (marginal q i.observe w / marginal p i.observe w))

end Endpoint

/-- Equation (2). The marginal weights are required only on atoms of
positive branch probability. No assumption of full support is needed.
Normalization does not enter this identity, so it also holds for
nonnegative finite measures with the displayed factorization. -/
theorem pair_identity [Fintype W] [Fintype V] [Fintype A]
    [Fintype W'] [Fintype V'] [Fintype A']
    (i : Endpoint Ω W V A) (j : Endpoint Ω W' V' A')
    {q p r : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x)
    (hfactor : ∀ x, 0 < q x → r x = p x * (i.weight q p x * j.weight q p x)) :
    kl q r = kl q p - kl (marginal q i.observe) (marginal p i.observe) -
      kl (marginal q j.observe) (marginal p j.observe) +
      i.armCost q p + j.armCost q p := by
  rw [i.siteCost_eq, j.siteCost_eq, i.armCost_eq hq, j.armCost_eq hq]
  unfold kl
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (hq x).eq_or_lt with hx | hx
  · simp [← hx]
  have hpx := hdom x hx
  obtain ⟨hsi, hai⟩ := i.ratios_pos hq hp hx hpx
  obtain ⟨hsj, haj⟩ := j.ratios_pos hq hp hx hpx
  have hi : 0 < i.weight q p x := div_pos hsi hai
  have hj : 0 < j.weight q p x := div_pos hsj haj
  rw [hfactor x hx, Real.log_div hx.ne' (mul_pos hpx (mul_pos hi hj)).ne',
    Real.log_div hx.ne' hpx.ne', Real.log_mul hpx.ne' (mul_pos hi hj).ne',
    Real.log_mul hi.ne' hj.ne']
  unfold Endpoint.weight
  rw [Real.log_div hsi.ne' hai.ne', Real.log_div hsj.ne' haj.ne']
  ring

end

end UniversalClique.RelativeEntropy
