module

public import UniversalClique.BranchTest
public import UniversalClique.CouplingFills
public import UniversalClique.LabelCoupling

/-!
# The full increments at one ordered pair

Append the labels to the history according to the conditional reference
kernels at their respective endpoints. The branch is arbitrary subject
to absolute continuity and consistent one-site marginals. These are
ordinary laws before clipping, with no postulated error comparisons.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.BranchTest

open Merge RelativeEntropy

variable {J H I X V L Z D : Type} [Fintype J] [Fintype H] [Fintype X] [Fintype Z]
  (b : BranchTest J H I X V L Z) (s : LocalData J H I X Z D)

def reference (t : TestIndex J H I) : Z × D × D → ℝ :=
  let (j,a,⟨(i,k),_⟩) := t
  ExtraLabels.law (b.pair j a i k) (b.left j i k) (b.right j i k)
    (s.labels j i a) (s.labels j k a)

def fstEnd (t : TestIndex J H I) : Endpoint (Z × D × D) (X × D) V L :=
  let (j,_,⟨(i,k),_⟩) := t
  ⟨ExtraLabels.left (b.left j i k), b.vertex j i ∘ Prod.fst, b.arm j i k ∘ Prod.fst⟩

def sndEnd (t : TestIndex J H I) : Endpoint (Z × D × D) (X × D) V L :=
  let (j,_,⟨(i,k),_⟩) := t
  ⟨ExtraLabels.right (b.right j i k), b.vertex j k ∘ Prod.fst, b.arm j k i ∘ Prod.fst⟩

variable [Fintype D]

def bad (t : TestIndex J H I) : Finset (Z × D × D) :=
  ExtraLabels.event (b.fail t.1 t.2.2.val.1 t.2.2.val.2)

structure Valid : Prop where
  labels_nn : ∀ j i a x d, 0 ≤ s.labels j i a x d
  labels_sum : ∀ j i a x, ∑ d, s.labels j i a x d = 1
  joint_nn : ∀ t z, 0 ≤ s.joint t z
  joint_sum : ∀ t, ∑ z, s.joint t z = 1
  dom : ∀ t z, 0 < s.joint t z → 0 < b.reference s t z
  first : ∀ t, marginal (s.joint t) (b.fstEnd t).observe = s.q t.1 t.2.2.val.1 t.2.1
  second : ∀ t, marginal (s.joint t) (b.sndEnd t).observe = s.q t.1 t.2.2.val.2 t.2.1

variable {b s} (h : b.Valid s)
include h

theorem Valid.extend (t : TestIndex J H I) :
    PairLaw.Coupling ((b.raw s).p t.1 t.2.2.val.1 t.2.1) ((b.raw s).p t.1 t.2.2.val.2 t.2.1)
      (b.fstEnd (D := D) t).vertex (b.sndEnd (D := D) t).vertex
      (b.fstEnd (D := D) t).arm (b.sndEnd (D := D) t).arm
      (b.reference s t) (b.fstEnd t).observe (b.sndEnd t).observe := by
  rcases t with ⟨j,a,⟨⟨i,k⟩,hne⟩⟩
  exact ExtraLabels.coupling (b.coupling j a i k hne) (h.labels_nn j i a)
    (h.labels_nn j k a) (h.labels_sum j i a) (h.labels_sum j k a)

theorem Valid.screens (t : TestIndex J H I) :
    Screens (b.reference s t) (b.bad t) (b.fstEnd t).observe (b.sndEnd t).observe Prod.fst ∧
    Screens (b.reference s t) (b.bad t) (b.sndEnd t).observe (b.fstEnd t).observe Prod.fst := by
  rcases t with ⟨j,a,⟨⟨i,k⟩,hne⟩⟩
  exact ExtraLabels.screens _ _ _ _ _ _ (b.coupling j a i k hne).nonneg
    (h.labels_sum j i a) (h.labels_sum j k a)

variable [Fintype I]

theorem Valid.increments (hn : 1 < (Fintype.card I : ℝ)) :
    Increments (b.raw s) b.site := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by exact_mod_cast hn)
  have all (j : J) (i : I) (a : H) :
      (∀ d, 0 ≤ s.q j i a d) ∧ (∀ d, 0 ≤ (b.raw s).p j i a d) ∧
      (∀ d, 0 < s.q j i a d → 0 < (b.raw s).p j i a d) ∧ (∑ d, s.q j i a d = 1) := by
    obtain ⟨k,hk⟩ := exists_ne i
    let t : TestIndex J H I := (j,a,⟨(i,k),hk.symm⟩)
    have hq : marginal (s.joint t) (b.fstEnd t).observe = s.q j i a := h.first t
    have hp : marginal (b.reference s t) (b.fstEnd t).observe = (b.raw s).p j i a :=
      (h.extend t).left_marginal
    rw [← hq, ← hp]
    have hpos := (h.extend t).nonneg
    refine ⟨marginal_nonneg (h.joint_nn _) _, marginal_nonneg hpos _, ?_, ?_⟩
    · intro d hd
      exact (marginal_nonneg hpos _ d).lt_of_ne fun he =>
        hd.ne' (marginal_zero_of_zero (h.joint_nn t) hpos (h.dom t) _ d he.symm)
    · simpa only [mul_one, h.joint_sum] using
        marginal_sum (s.joint t) (b.fstEnd t).observe (fun _ => 1)
  refine ⟨fun j i a => (all j i a).1, fun j i a => (all j i a).2.1,
    fun j i a => (all j i a).2.2.1, fun j i a => (all j i a).2.2.2, ?_, ?_⟩
  · intro j i a
    simp only [raw, Fintype.sum_prod_type, ← Finset.mul_sum, h.labels_sum, mul_one, b.site_sum]
  · intro j i a x
    classical
    change _ = marginal (fun y : X × D => b.site j i a y.1 * s.labels j i a y.1 y.2) Prod.fst x
    simp only [marginal, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h.labels_sum]

end UniversalClique.Disjoint.BranchTest
