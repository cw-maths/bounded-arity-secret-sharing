module

public import UniversalClique.GlobalTests

/-!
# From the global decoder error to the clipped one-history error

Apply the conditional estimate only at histories of positive mass.
Every cost on the right is evaluated in the original array. The same
raw singleton weights will be used to build the merged experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.BranchTest

open Merge

variable {J H I X V A Z W : Type} [Fintype J] [Fintype H] [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Z] [Fintype W] (b : BranchTest J H I X V A Z)
  (x : Raw J H I X W) (K : ℝ) (u : J → I → H → X → ℝ)

def term (j : J) (a : H) (i k : I) : ℝ :=
  let f := (x.branch K b.hist u).tilt
  ∑ z, b.pair j a i k z *
    (if b.fail j i k z then f j i a (b.left j i k z) * f j k a (b.right j i k z) else 0)

def weighted : ℝ :=
  ∑ t : TestIndex J H I, testMass b.w b.hist t *
    b.term x K u t.1 t.2.1 t.2.2.val.1 t.2.2.val.2

end UniversalClique.Disjoint.BranchTest

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy PartitionSampling PartitionSampling.Template Merge
open _root_.UniversalClique.Disjoint
open scoped Classical

variable {m R : ℕ} {Ω H W V A L Y X Z : Type}
  [Fintype Ω] [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L]
  [Fintype X] [Fintype Z]
  {r : Records m Ω H W V A L} {d : Tests m Ω W L Y} {q p : Ω → ℝ}
  {hm : 2 * R ≤ m} {s : Bool} {o : Reading m R W Y X}
  {b : BranchTest (Context m R) H (Slots m R) X V A Z}

omit [Fintype V] [Fintype A] in
theorem Fits.term (h : Fits r d q p hm s o b) (hq : Change q p) (hp : ∀ z, 0 ≤ p z)
    (K : ℝ) (u : Context m R → Slots m R → H → X → ℝ)
    (t : Ticket m R H) (ht : 0 < r.slotMass q hm s t) :
    b.term (raw r q p hm s o b) K u t.1 t.2.1 t.2.2.val.1 t.2.2.val.2 =
    ∑ z ∈ d.failure s t, r.slotLaw p hm s t z *
      ((r.slotLeft hm s t).projected (r.slotLaw q hm s t) (r.slotLaw p hm s t)
        (o.obs t.1 t.2.2.val.1) K (o.obs t.1 t.2.2.val.1 z.1) *
       (r.slotRight hm s t).projected (r.slotLaw q hm s t) (r.slotLaw p hm s t)
        (o.obs t.1 t.2.2.val.2) K (o.obs t.1 t.2.2.val.2 z.2.1)) := by
  have ha := slot_support hq.nn t ht
  have ha' := hq.support hp ha
  rcases t with ⟨j,a,⟨⟨i,k⟩,hne⟩⟩
  let f := ((raw r q p hm s o b).branch K b.hist u).tilt
  refine (h.pair j a i k hne ha' (f j i a) (f j k a)).symm.trans ?_
  have he (l : Slots m R) : f j l a =
      Pool.mean (r.one p (selected hm s j) (site j l) a)
        (fun w => min K (r.one q (selected hm s j) (site j l) a w /
          r.one p (selected hm s j) (site j l) a w)) (o.obs j l) := by
    simp only [f, raw, Raw.branch, b.fromRecords_q r q p _ _ _ _ j l a ha,
      b.fromRecords_p r q p _ _ _ _ j l a ha]
    rfl
  simp only [he, Endpoint.projected, slotLeft, slotRight, left, right, slotLaw, two, marginal_given]
  rfl

theorem Fits.weighted (h : Fits r d q p hm s o b) (ref : r.Model p) (hd : d.CorrectReading r)
    (hq : Change q p) (hp : ∀ z, 0 ≤ p z) {C K ε : ℝ}
    (he : r.Estimates q p C R) (herr : d.error q s ≤ ε) (hr : 0 < R)
    (hn : 2 ≤ m - 2 * R) (hrn : R < m - 2 * R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (u : Context m R → Slots m R → H → X → ℝ) :
    b.weighted (raw r q p hm s o b) K u ≤ testError C K ε R (Fintype.card (Slots m R)) := by
  have hn' : 1 < (Fintype.card (Slots m R) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 1 < m - 2 * R from hn)
  have nn : ∀ j a, 0 ≤ r.slotHist q hm s j a := fun _ => marginal_nonneg hq.nn _
  have norm : ∀ j, ∑ a, r.slotHist q hm s j a = 1 := by rw [← h.history]; exact b.hist_sum
  have pos (t : Ticket m R H) (ht : 0 < r.slotMass q hm s t) :=
    hq.support hp (slot_support hq.nn t ht)
  obtain ⟨hpair,hu,hv⟩ := he.costs hm hn hrn s hC
  have htest := supported_test (r.slotMass q hm s) (r.slotLaw q hm s) (r.slotLaw p hm s)
    (r.slotLeft hm s) (r.slotRight hm s) (fun t => o.obs t.1 t.2.2.val.1)
    (fun t => o.obs t.1 t.2.2.val.2) (d.failure s) C K ε R (Fintype.card (Slots m R)) hK
    (testMass_nn _ _ weight_nonneg nn hn') (testMass_sum _ _ (weight_sum hr) norm hn')
    (fun t => given_nn _ _ hq.nn _) (fun t => given_nn _ _ hp _)
    (fun t => given_dom _ _ hq.nn hp hq.dom _)
    (fun t ht => given_sum _ _ _ _ (slot_support hq.nn t ht))
    (fun t ht => ref.independent _ _ _ (site_fresh hm s _ _) (site_fresh hm s _ _)
      (site_ne t.1 t.2.2.property) _ (pos t ht))
    (fun t ht => ref.fillings _ _ _ (site_fresh hm s _ _) (site_fresh hm s _ _)
      (site_ne t.1 t.2.2.property) _ (pos t ht))
    (fun t ht => (h.screen t (pos t ht)).1) (fun t ht => (h.screen t (pos t ht)).2)
    ((global_error hd hq.nn hm s hn hr).trans_le herr) hpair hu hv
  refine le_trans (le_of_eq ?_) htest
  unfold BranchTest.weighted
  rw [h.outer, h.history]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw : 0 ≤ r.slotMass q hm s t := testMass_nn _ _ weight_nonneg nn hn' _
  rcases hw.eq_or_lt with ht | ht
  · unfold slotMass at *
    rw [← ht, zero_mul, zero_mul]
  · exact congrArg (r.slotMass q hm s t * ·) (h.term hq hp K u t ht)

end UniversalClique.HistoryChain.Records
