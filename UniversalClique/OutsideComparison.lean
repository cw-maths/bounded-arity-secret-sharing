module

public import UniversalClique.OutsideKeys
public import UniversalClique.BranchCommon

/-!
# Joint guarantees for the comparison with real outsiders

The two activated laws share the same native marginal and the same
message and outside marginal. The common comparison law makes the
message and the target keys independent conditional on the outside
context. Its cost is linear in the number of targets.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)

structure OutsideComparison (T B : Finset (Fin k)) (C δ : ℝ) : Prop where
  ref_nn : ∀ z, 0 ≤ v.comparison T B z
  ref_sum : ∑ z, v.comparison T B z = 1
  nn : ∀ s z, 0 ≤ v.actual T B s z
  norm : ∀ s, ∑ z, v.actual T B s z = 1
  dom : ∀ s z, 0 < v.actual T B s z → 0 < v.comparison T B z
  cost : kl (v.actual T B false) (v.comparison T B) + kl (v.actual T B true) (v.comparison T B)
    ≤ 2 * (Real.log 2 * (C * T.card + 1))
  native : ∀ s, marginal (v.actual T B s) (fun z => (z.1,z.2.2)) =
    marginal (v.comparison T B) (fun z => (z.1,z.2.2))
  public_law : ∀ s, marginal (v.actual T B s) Prod.snd = marginal (v.comparison T B) Prod.snd
  singleton : ∀ i : T, marginal (v.actual T B false) (one i) =
    marginal (v.actual T B true) (one i)
  decodes : ∀ i j : T, i ≠ j → ∃ d : X × X × X × X → Bool, ∀ s,
    marginal (v.actual T B s) (pairTest i j d) (!s) ≤ 2*δ

theorem outside_comparison {T B : Finset (Fin k)} {δ C : ℝ}
    (ha : v.Accurate δ) (hw : v.setup.Within C) (ht : 2 ≤ T.card) (hb : Disjoint T B) :
    v.OutsideComparison T B C δ := by
  have hn := v.original_nn T B
  have hp := full_private v.law (targets T) Prod.fst (message T) (outside B)
    (v.message_private ha ht hb)
  have hq : ∀ z, 0 ≤ v.withBit T B z := weights_nn _
  refine ⟨split_nn _ hn,split_sum _ hn (v.original_sum T B),
    fun s z => mul_nonneg (by norm_num) (hq (z.1,(s,z.2.1),z.2.2)),
    branch_sum v.law _ _ _ _ v.fair,?_,v.outside_cost ha hw ht hb,?_,?_,?_,
    v.outside_decoding ha ht B⟩
  · intro s z hz
    have hpos := pos_of_mul_pos_right hz (by norm_num : (0 : ℝ) ≤ 2)
    have hsplit : branch (splitLaw (v.withBit T B)) s = v.comparison T B :=
      split_branch _ hp s
    rw [← hsplit]
    exact mul_pos (by norm_num) (split_dom _ hq _ hpos)
  · intro s
    have he := branch_private v.law (targets T) Prod.fst (message T) (outside B)
      (fun z => (z.1,z.2.2)) (v.native_private ha T B)
    exact (common_projection _ _ he s).trans (split_first _ hn).symm
  · intro s
    have he := branch_private v.law (targets T) Prod.fst (message T) (outside B)
      Prod.snd (v.message_private ha ht hb)
    exact (common_projection _ _ he s).trans (split_second _ hn).symm
  intro i
  exact branch_private v.law _ _ _ _ (one i) (v.singleton_private ha ht hb i)

end UniversalClique.FiniteSetup
