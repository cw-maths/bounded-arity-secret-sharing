module

public import UniversalClique.LabelledTest

/-!
# From the unweighted decoder error and the KL bounds to a one-history test

All bounds are on joint laws before clipping. The site weight in the
conclusion depends only on the one-site marginal and reference label
kernel. In particular it cannot change with the choice of partner.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.BranchTest

open Merge RelativeEntropy

variable {J H I X V L Z D : Type} [Fintype J] [Fintype H] [Fintype X] [Fintype Z]
  [Fintype D] [Fintype I] [DecidableEq I]
  (b : BranchTest J H I X V L Z) (s : LocalData J H I X Z D)

def mean (f : TestIndex J H I → ℝ) : ℝ :=
  ∑ t, testMass b.w b.hist t * f t

variable [Fintype V] [Fintype L]

/-- The single-history quantities in (3), with an ordinary probability
of decoder failure. The denominator uses the tested pool's size n. -/
structure Budget (C ε : ℝ) (R : ℕ) : Prop extends b.Valid s where
  singleton : b.cost s ≤ Fintype.card I * (4 * C)
  error : b.mean (fun t => ∑ z ∈ b.bad t, s.joint t z) ≤ ε
  pair : b.mean (fun t => kl (s.joint t) (comparison (b.fstEnd t) (b.sndEnd t)
    (s.joint t) (b.reference s t))) ≤ 8 * C / R + 8 * C / ((Fintype.card I : ℝ) - R)
  arm₀ : b.mean (fun t => (b.fstEnd t).armCost (s.joint t) (b.reference s t)) ≤
    4 * C / ((Fintype.card I : ℝ) - R)
  arm₁ : b.mean (fun t => (b.sndEnd t).armCost (s.joint t) (b.reference s t)) ≤
    4 * C / ((Fintype.card I : ℝ) - R)

variable {b s} {C ε K : ℝ} {R : ℕ}

omit [Fintype V] [Fintype L] [Fintype I] [DecidableEq I] in
theorem Valid.project (h : b.Valid s) (K : ℝ) (t : TestIndex J H I) :
    (∑ z ∈ b.bad t, b.reference s t z *
      ((b.fstEnd t).projected (s.joint t) (b.reference s t) Prod.fst K ((b.fstEnd t).observe z).1 *
       (b.sndEnd t).projected (s.joint t) (b.reference s t) Prod.fst K ((b.sndEnd t).observe z).1)) =
    ∑ z, b.pair t.1 t.2.1 t.2.2.val.1 t.2.2.val.2 z *
      (if b.fail t.1 t.2.2.val.1 t.2.2.val.2 z then
        b.tilt s K t.1 t.2.2.val.1 t.2.1 (b.left t.1 t.2.2.val.1 t.2.2.val.2 z) *
        b.tilt s K t.1 t.2.2.val.2 t.2.1 (b.right t.1 t.2.2.val.1 t.2.2.val.2 z)
       else 0) := by
  simp only [Endpoint.projected, h.first t, h.second t, (h.extend t).left_marginal,
    (h.extend t).right_marginal]
  rcases t with ⟨j,a,⟨⟨i,k⟩,hne⟩⟩
  exact ExtraLabels.event_sum (b.pair j a i k) (b.left j i k) (b.right j i k)
    _ _ (b.fail j i k) (h.labels_sum j i a) (h.labels_sum j k a)
    (fun z => b.tilt s K j i a (b.left j i k z) * b.tilt s K j k a (b.right j i k z))

theorem Budget.error_le (h : b.Budget s C ε R) (hn : 1 < (Fintype.card I : ℝ)) (hK : 0 ≤ K) :
    b.error s K ≤ testError C K ε R (Fintype.card I) := by
  have v := h.toValid
  have he := projected_mean_test (testMass b.w b.hist) s.joint (b.reference s)
    b.fstEnd b.sndEnd (fun _ => Prod.fst) (fun _ => Prod.fst) b.bad C K ε R (Fintype.card I)
    hK (testMass_nn _ _ b.w_nn b.hist_nn hn) (testMass_sum _ _ b.w_sum b.hist_sum hn)
    v.joint_nn (fun t => (v.extend t).nonneg) v.dom v.joint_sum
    (fun t => (v.extend t).vertices) (fun t => (v.extend t).fillings)
    (fun t => (v.screens t).1) (fun t => (v.screens t).2) h.error h.pair h.arm₀ h.arm₁
  refine le_trans (le_of_eq ?_) he
  have hm := testMass_mean b.w b.hist (fun j a i k =>
    ∑ z, b.pair j a i k z * (if b.fail j i k z then
      b.tilt s K j i a (b.left j i k z) * b.tilt s K j k a (b.right j i k z) else 0))
  exact hm.symm.trans (Finset.sum_congr rfl fun t _ =>
    congrArg (testMass b.w b.hist t * ·) (v.project K t).symm)

end UniversalClique.Disjoint.BranchTest
