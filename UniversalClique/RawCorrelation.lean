module

public import UniversalClique.KeyCorrelation
public import UniversalClique.KeyWeights
public import UniversalClique.FiniteSetup

/-!
# Conditional total correlation of a finite setup

For the actual key distribution, subtract the public entropy from
each key entropy and from the joint entropy. The resulting correlation
in nats is bounded by charging each unordered pair once in bits and
using that the natural logarithm of two is at most one.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open FiniteScore RelativeEntropy Finset
open BoundedArity

variable {k : ℕ} {X : Type} [Fintype X] (u : FiniteSetup k X)

theorem observe_keyH (S : Finset (Fin k)) :
    entropy (marginal (weights u.keyLaw) (observe S)) -
      entropy (weights (u.keyLaw.map Prod.fst)) = Real.log 2 * u.setup.keyH S := by
  rw [weights_map, weights_entropy, weights_entropy, keyLaw, PMF.map_comp, PMF.map_comp,
    ← mul_sub, Setup.keyH]
  apply congrArg (Real.log 2 * ·)
  refine congrArg₂ (· - ·) ?_ rfl
  apply entropy_of_same_fibers u.law u.setup.entropyFinite
  intro a b
  simp only [Function.comp_apply, observe_eq, Setup.givenKeys, Prod.mk.injEq]
  rw [u.setup.toDeal.view_eq_iff (A := S) (a := a) (b := b)]
  rfl

theorem coord_keyH (i : Fin k) :
    entropy (marginal (weights u.keyLaw) (coord i)) -
      entropy (weights (u.keyLaw.map Prod.fst)) = Real.log 2 * u.setup.keyH {i} := by
  rw [weights_map, weights_entropy, weights_entropy, keyLaw, PMF.map_comp, PMF.map_comp,
    ← mul_sub, Setup.keyH]
  apply congrArg (Real.log 2 * ·)
  refine congrArg₂ (· - ·) ?_ rfl
  apply entropy_of_same_fibers u.law u.setup.entropyFinite
  intro a b
  simp only [Function.comp_apply, coord, Setup.givenKeys, Prod.mk.injEq]
  rw [u.setup.toDeal.view_eq_iff (A := {i}) (a := a) (b := b)]
  simp only [mem_singleton, forall_eq]
  rfl

theorem raw_correlation {C : ℝ} (hc : 0 ≤ C) (hw : u.setup.Within C) (S : Finset (Fin k)) :
    (∑ i ∈ S, (entropy (marginal (weights u.keyLaw) (coord i)) -
      entropy (weights (u.keyLaw.map Prod.fst)))) -
      (entropy (marginal (weights u.keyLaw) (observe S)) -
        entropy (weights (u.keyLaw.map Prod.fst))) ≤ C * (S.card : ℝ)^2 := by
  have ht := u.setup.key_TC_bound hw S ∅ (by simp)
  simp only [u.setup.keyH_empty, sub_zero, union_empty] at ht
  have hb : C * S.card * (S.card - (1 : ℝ)) / 2 ≤ C * (S.card : ℝ)^2 := by
    linarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) S.card),
      mul_nonneg hc (sq_nonneg (S.card : ℝ))]
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  simp only [u.coord_keyH, u.observe_keyH, ← mul_sum, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left (ht.trans hb) log_two_pos.le).trans
    (mul_le_of_le_one_left (by positivity) hl)

end UniversalClique.FiniteSetup
