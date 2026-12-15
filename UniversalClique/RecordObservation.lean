module

public import UniversalClique.HistoryRecords
public import UniversalClique.MergeUpper

/-!
# Returning from conditional increments to global observations

The unweighted singleton law and the failure probability of an ordered
pair are recovered by averaging over the history. The one-site KL cost
is exactly the divergence increment. These equalities include histories
of mass zero.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open RelativeEntropy HistoryChoice Finset
open scoped Classical

/-- Forgetting information cannot increase total variation. -/
theorem MergeUpper.tv_marginal {X Y : Type*} [Fintype X] [Fintype Y]
    (q p : X → ℝ) (g : X → Y) :
    tv (marginal q g) (marginal p g) ≤ tv q p := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h (y : Y) : |marginal q g y - marginal p g y| ≤ marginal (fun x => |q x - p x|) g y := by
    unfold marginal
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro x _
    by_cases e : g x = y <;> simp [e]
  apply (sum_le_sum (fun y _ => h y)).trans_eq
  simpa only [mul_one] using marginal_sum (fun x => |q x - p x|) g (fun _ => 1)

namespace HistoryChain.Records

variable {m : ℕ} {Ω H W V A L X : Type}
  [Fintype Ω] [Fintype H] [Fintype W]
  (r : Records m Ω H W V A L) {q p : Ω → ℝ}

/-- The marginal of the observed site after averaging the full increment
over the branch history equals its global law. -/
theorem observation (hq : ∀ ω, 0 ≤ q ω) (S : Finset (Fin m)) (i : Fin m)
    (o : W → X) (x : Ω → X) (he : o ∘ r.inc S i = x) (z : X) :
    (∑ a, marginal q (r.hist S) a * marginal (r.one q S i a) o z) = marginal q x z := by
  subst x
  simpa only [one, marginal, Function.comp_apply, mul_ite, mul_one, mul_zero] using
    integrate_given (r.hist S) (r.inc S i) hq (fun _ w => if o w = z then 1 else 0)

variable [Fintype L]

/-- A test on the pair, including the pair-only label, recovers the
same probability of failure in the full observation space. -/
theorem failure [DecidableEq W] [DecidableEq L] (hq : ∀ ω, 0 ≤ q ω)
    (S : Finset (Fin m)) (i k : Fin m) (B : Finset (W × W × L)) :
    (∑ a, marginal q (r.hist S) a * ∑ z ∈ B, r.two q S i k a z) =
      ∑ ω, q ω * (if r.joint S i k ω ∈ B then 1 else 0) := by
  have h := integrate_given (r.hist S) (r.joint S i k) hq
    (fun _ z => if z ∈ B then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter] at h
  simpa only [two, mul_ite, mul_one, mul_zero, ← sum_filter] using h

variable [Fintype V] [Fintype A]

/-- Adding one fresh site costs the average KL of its increment. -/
theorem increment (ref : r.Reference p) (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
    (hd : ∀ ω, 0 < q ω → 0 < p ω) (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    (∑ a, marginal q (r.hist S) a * kl (r.one q S i a) (r.one p S i a)) =
      historyKL r.hist q p (insert i S) - historyKL r.hist q p S := by
  have he := info_congr (r.hist (insert i S)) (fun ω => (r.hist S ω, r.inc S i ω)) q p
    (fun ω ω' => by simpa only [Prod.mk.injEq] using ref.single S i hi ω ω')
  unfold info at he
  unfold historyKL one
  rw [he, kl_chain _ _ hq hp hd]

omit [Fintype H] in
theorem left_arm (q p : Ω → ℝ) (S : Finset (Fin m)) (i k : Fin m) (a : H) :
    (r.left S i k).armCost (r.two q S i k a) (r.two p S i k a) =
      (Endpoint.mk id (r.vertex S i) (r.arm S i k)).armCost (r.one q S i a) (r.one p S i a) := by
  rw [Endpoint.armCost_marginal]
  simp only [two, marginal_given]
  rfl

omit [Fintype H] in
theorem right_arm (q p : Ω → ℝ) (S : Finset (Fin m)) (i k : Fin m) (a : H) :
    (r.right S i k).armCost (r.two q S i k a) (r.two p S i k a) =
      (Endpoint.mk id (r.vertex S k) (r.arm S k i)).armCost (r.one q S k a) (r.one p S k a) := by
  rw [Endpoint.armCost_marginal]
  simp only [two, marginal_given]
  rfl

end HistoryChain.Records
end UniversalClique
