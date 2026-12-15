module

public import UniversalClique.SlotAverage
public import UniversalClique.RecordProfiles
public import UniversalClique.RecordObservation

/-!
# The information costs of the permuted tests

A ticket consists of the common length and permutation, a branch
history value, and two distinct tested slots. The expected conditional
pair divergence and both directed arm costs recover the original
averages for that branch. The estimates with the smaller tested pool
in the denominator suffice for the projected decoder test.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy HistoryChoice PartitionSampling PartitionSampling.Template _root_.UniversalClique.Disjoint

abbrev Ticket (m R : ℕ) (H : Type) := TestIndex (Context m R) H (Fin (m - 2 * R))

variable {m R : ℕ} {Ω H W V A L : Type} [Fintype Ω]
  (r : Records m Ω H W V A L) (q : Ω → ℝ) (hm : 2 * R ≤ m) (s : Bool)

def slotHist (j : Context m R) : H → ℝ := marginal q (r.hist (selected hm s j))

def slotLaw (t : Ticket m R H) : W × W × L → ℝ :=
  r.two q (selected hm s t.1) (site t.1 t.2.2.val.1) (site t.1 t.2.2.val.2) t.2.1

def slotLeft (t : Ticket m R H) : Endpoint (W × W × L) W V A :=
  r.left (selected hm s t.1) (site t.1 t.2.2.val.1) (site t.1 t.2.2.val.2)

def slotRight (t : Ticket m R H) : Endpoint (W × W × L) W V A :=
  r.right (selected hm s t.1) (site t.1 t.2.2.val.1) (site t.1 t.2.2.val.2)

def slotMass : Ticket m R H → ℝ := testMass weight (r.slotHist q hm s)

variable [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L]
  {r q} {p : Ω → ℝ} {C : ℝ}

/-- The same experiment, including the common permutation and ordered
pair of tested slots, meets all three comparison budgets. -/
theorem Estimates.costs (h : r.Estimates q p C R) (hm : 2 * R ≤ m)
    (hn : 2 ≤ m - 2 * R) (hrn : R < m - 2 * R) (s : Bool) (hC : 0 ≤ C) :
    (∑ t, r.slotMass q hm s t * kl (r.slotLaw q hm s t)
      (comparison (r.slotLeft hm s t) (r.slotRight hm s t)
        (r.slotLaw q hm s t) (r.slotLaw p hm s t))) ≤
        8 * C / R + 8 * C / ((Fintype.card (Fin (m - 2 * R)) : ℝ) - R) ∧
    (∑ t, r.slotMass q hm s t * (r.slotLeft hm s t).armCost
      (r.slotLaw q hm s t) (r.slotLaw p hm s t)) ≤
        4 * C / ((Fintype.card (Fin (m - 2 * R)) : ℝ) - R) ∧
    (∑ t, r.slotMass q hm s t * (r.slotRight hm s t).armCost
      (r.slotLaw q hm s t) (r.slotLaw p hm s t)) ≤
        4 * C / ((Fintype.card (Fin (m - 2 * R)) : ℝ) - R) := by
  have ha : (R : ℝ) < Fintype.card (Fin (m - 2 * R)) := by
    rw [Fintype.card_fin]
    exact_mod_cast hrn
  have hb : (Fintype.card (Fin (m - 2 * R)) : ℝ) ≤ m := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.sub_le m (2 * R)
  have weaken (x : ℝ) (hx : 0 ≤ x) : x / ((m : ℝ) - R) ≤
      x / ((Fintype.card (Fin (m - 2 * R)) : ℝ) - R) :=
    div_le_div_of_nonneg_left hx (sub_pos.mpr ha) (sub_le_sub_right hb _)
  unfold slotMass
  refine ⟨?_, ?_, ?_⟩
  · refine (sample_test hm hn s (r.slotHist q hm s) _ (r.pair q p) ?_).trans_le
      (h.pair.trans (add_le_add le_rfl (weaken _ (by positivity))))
    intro j i k hne
    rfl
  · refine (sample_test hm hn s (r.slotHist q hm s) _ (r.u q p) ?_).trans_le
      (h.arm.trans (weaken _ (by positivity)))
    intro j i k hne
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (r.slotHist q hm s j a * ·) (r.left_arm q p _ _ _ a)
  · refine (sample_test hm hn s (r.slotHist q hm s) _ (fun S i k => r.u q p S k i) ?_).trans_le
      (h.reverse.trans (weaken _ (by positivity)))
    intro j i k hne
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (r.slotHist q hm s j a * ·) (r.right_arm q p _ _ _ a)

end UniversalClique.HistoryChain.Records
