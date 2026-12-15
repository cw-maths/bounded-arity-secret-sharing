module

public import UniversalClique.Comparison

/-!
# Conditioning a pair on its actual history

Use a common finite outcome space and project onto a history H and an
increment Z. The observation Z may contain one site or the tested pair.
At null history values the conditional mass function is zero. Its
contribution to every averaged identity is zero.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain

open RelativeEntropy
open scoped Classical

variable {Ω H Z X : Type*} [Fintype Ω] [Fintype H] [Fintype Z]

/-- Conditional mass of the record z given the value a of the history h. -/
def given (q : Ω → ℝ) (h : Ω → H) (z : Ω → Z) (a : H) (b : Z) : ℝ :=
  marginal q (fun ω => (h ω, z ω)) (a,b) / marginal q h a

variable {q p : Ω → ℝ} (h : Ω → H) (z : Ω → Z)

omit [Fintype H] [Fintype Z] in
theorem given_nn (hq : ∀ ω, 0 ≤ q ω) (a : H) (b : Z) : 0 ≤ given q h z a b :=
  div_nonneg (marginal_nonneg hq _ _) (marginal_nonneg hq _ _)

omit [Fintype H] [Fintype Z] in
theorem given_dom (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
    (hd : ∀ ω, 0 < q ω → 0 < p ω) (a : H) (b : Z)
    (hb : 0 < given q h z a b) : 0 < given p h z a b := by
  unfold given at *
  apply div_pos
  · apply lt_of_le_of_ne (marginal_nonneg hp _ _)
    intro e
    exact hb.ne' (by rw [marginal_zero_of_zero hq hp hd _ _ e.symm, zero_div])
  · apply lt_of_le_of_ne (marginal_nonneg hp _ _)
    intro e
    exact hb.ne' (by rw [marginal_zero_of_zero hq hp hd _ _ e.symm, div_zero])

omit [Fintype H] in
theorem marginal_given (q : Ω → ℝ) (f : Z → X) (a : H) :
    marginal (given q h z a) f = given q h (f ∘ z) a := by
  funext x
  have he (b : Z) : (if f b = x then given q h z a b else 0) =
      (∑ ω, if f b = x then (if (h ω, z ω) = (a,b) then q ω else 0) else 0) *
        (marginal q h a)⁻¹ := by
    by_cases e : f b = x <;> simp [e, given, marginal, div_eq_mul_inv]
  rw [marginal]
  simp_rw [he]
  rw [← Finset.sum_mul, given, div_eq_mul_inv]
  apply congrArg (· * (marginal q h a)⁻¹)
  rw [marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (z ω)]
  · by_cases e : f (z ω) = x <;> simp [e]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [Fintype H] in
theorem given_sum (q : Ω → ℝ) (a : H) (ha : 0 < marginal q h a) :
    ∑ b, given q h z a b = 1 := by
  unfold given
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ b, marginal q (fun ω => (h ω, z ω)) (a,b)) = marginal q h a := by
    unfold marginal
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hh : h ω = a <;> simp [hh]
  rw [hsum, mul_inv_cancel₀ ha.ne']

/-- Exact averaging of any test over the history and its conditional law. -/
theorem integrate_given (hq : ∀ ω, 0 ≤ q ω) (f : H → Z → ℝ) :
    (∑ a, marginal q h a * ∑ b, given q h z a b * f a b) =
      ∑ ω, q ω * f (h ω) (z ω) := by
  let t := fun ω => (h ω, z ω)
  rw [← marginal_sum q t (fun y => f y.1 y.2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, given]
  by_cases h0 : marginal q h a = 0
  · have hz : marginal q t (a,b) = 0 := by
      apply Finset.sum_eq_zero
      intro ω _
      split
      next e =>
        rcases (hq ω).eq_or_lt with he | he
        · exact he.symm
        · have hh : h ω = a := congrArg Prod.fst e
          exact ((marginal_pos hq he h).ne' (hh.symm ▸ h0)).elim
      next => rfl
    rw [h0, zero_mul, hz]
  · rw [mul_div_cancel₀ _ h0]

/-- The divergence of an increment averaged over the true history law
is the difference of two divergences on the original probability space. -/
theorem kl_chain (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
    (hd : ∀ ω, 0 < q ω → 0 < p ω) :
    (∑ a, marginal q h a * kl (given q h z a) (given p h z a)) =
      kl (marginal q (fun ω => (h ω, z ω))) (marginal p (fun ω => (h ω, z ω))) -
        kl (marginal q h) (marginal p h) := by
  let t := fun ω => (h ω, z ω)
  unfold kl
  rw [integrate_given h z hq (fun a b => Real.log (given q h z a b / given p h z a b)),
    marginal_sum q t (fun y => Real.log (marginal q t y / marginal p t y)),
    marginal_sum q h (fun a => Real.log (marginal q h a / marginal p h a)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rcases (hq ω).eq_or_lt with hω | hω
  · simp [← hω]
  have qt := marginal_pos hq hω t
  have pt := marginal_pos hp (hd ω hω) t
  have qh := marginal_pos hq hω h
  have ph := marginal_pos hp (hd ω hω) h
  change q ω * Real.log ((marginal q t (t ω) / marginal q h (h ω)) /
    (marginal p t (t ω) / marginal p h (h ω))) = _
  rw [Real.log_div (div_pos qt qh).ne' (div_pos pt ph).ne',
    Real.log_div qt.ne' qh.ne', Real.log_div pt.ne' ph.ne',
    Real.log_div qt.ne' pt.ne', Real.log_div qh.ne' ph.ne']
  ring


/-- KL of a projected record. -/
def info (q p : Ω → ℝ) (h : Ω → H) : ℝ := kl (marginal q h) (marginal p h)

/-- Equal partitions of the outcome space have identical information
costs. This permits reordering a history, changing its alphabet, and
retaining or deleting redundant observations. -/
theorem info_congr (q p : Ω → ℝ)
    (he : ∀ ω ω', h ω = h ω' ↔ z ω = z ω') : info q p h = info q p z := by
  have mass (r : Ω → ℝ) (ω : Ω) : marginal r h (h ω) = marginal r z (z ω) := by
    unfold marginal
    simp only [he]
  unfold info kl
  rw [marginal_sum q h (fun a => Real.log (marginal q h a / marginal p h a)),
    marginal_sum q z (fun b => Real.log (marginal q z b / marginal p z b))]
  simp only [mass]

variable {W V A W' V' A' : Type*} [Fintype W] [Fintype V] [Fintype A]
  [Fintype W'] [Fintype V'] [Fintype A']

/-- The averaged form of equation (2) for a fixed set of history indices
and a fixed ordered pair. The records h, hi, hj, hij may be encoded in
any finite alphabet. The last three hypotheses specify exactly which
information each of the enlarged records contains. -/
theorem pair_chain
    (i : Endpoint Z W V A) (j : Endpoint Z W' V' A')
    (hi hj hij : Ω → H)
    (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
    (hd : ∀ ω, 0 < q ω → 0 < p ω)
    (ei : ∀ ω ω', hi ω = hi ω' ↔ h ω = h ω' ∧ i.observe (z ω) = i.observe (z ω'))
    (ej : ∀ ω ω', hj ω = hj ω' ↔ h ω = h ω' ∧ j.observe (z ω) = j.observe (z ω'))
    (eij : ∀ ω ω', hij ω = hij ω' ↔ h ω = h ω' ∧ z ω = z ω') :
    let Q := given q h z
    let P := given p h z
    (∑ a, marginal q h a * kl (Q a) (comparison i j (Q a) (P a))) =
      info q p hij - info q p h -
      (info q p hi - info q p h) - (info q p hj - info q p h) +
      (∑ a, marginal q h a * i.armCost (Q a) (P a)) +
      (∑ a, marginal q h a * j.armCost (Q a) (P a)) := by
  have ri := info_congr hi (fun ω => (h ω, i.observe (z ω))) q p
    (fun ω ω' => by simpa only [Prod.mk.injEq] using ei ω ω')
  have rj := info_congr hj (fun ω => (h ω, j.observe (z ω))) q p
    (fun ω ω' => by simpa only [Prod.mk.injEq] using ej ω ω')
  have rij := info_congr hij (fun ω => (h ω, z ω)) q p
    (fun ω ω' => by simpa only [Prod.mk.injEq] using eij ω ω')
  have hc (a : H) := comparison_identity i j (given_nn h z hq a)
    (given_nn h z hp a) (given_dom h z hq hp hd a)
  dsimp only
  rw [ri, rj, rij]
  simp only [hc, marginal_given, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, kl_chain _ _ hq hp hd, info, Function.comp_apply]

end UniversalClique.HistoryChain
