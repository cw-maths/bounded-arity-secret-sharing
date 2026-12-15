module

public import UniversalClique.Rekey
public import UniversalClique.UniformPrefix
public import UniversalClique.WideProfile
public import UniversalClique.PermutationPrice
public import UniversalClique.PrefixMap

/-!
# Obtaining simultaneous price profiles from a wide setup

Reveal the first r keys in the order π and retain the following k keys.
First average over π for each fixed r. Then use a single mixture over both
indices, public to all parties, so that both bounds hold in one setup.
-/

@[expose] public section

namespace UniversalClique.Setup

open Finset

variable {k : ℕ} (u : Setup (4 * k))

/-- One component of the mixture, retaining positions r through r+k-1. -/
def window (r : Fin k) (π : Equiv.Perm (Fin (4 * k))) : Setup k :=
  u.rekey ((Prefix.after r).trans π.toEmbedding) ((Prefix.first (4 * k) r.val).map π.toEmbedding)

theorem window_implements (hu : u.Implements) (r : Fin k) (π : Equiv.Perm (Fin (4 * k))) :
    (u.window r π).Implements :=
  u.rekey_implements _ _ hu (Prefix.after_free_map r π)

/-- The two selected keys are distinct and the number of keys already
known is the sum of the local and disclosed context sizes. -/
theorem window_dep (r : Fin k) (i j : Fin k) (hij : i ≠ j)
    (A : Finset (Fin k)) (hi : i ∉ A) (hj : j ∉ A) :
    Prefix.mean (fun π => (u.window r π).dependence i j A) =
      Prefix.profile u.keyH (A.card + r.val) - Prefix.profile u.keyH (A.card + r.val + 1) := by
  have h := u.mean_dependence (Prefix.before r A) (Prefix.after r i) (Prefix.after r j)
    (Prefix.after_notMem r A i hi) (Prefix.after_notMem r A j hj) ((Prefix.after r).injective.ne hij)
  rw [Prefix.before_card] at h
  simp only [window, rekey_dependence, Prefix.before_map]
  exact h

/-- A single dominating price D may be averaged even though the target
changes with the permutation. -/
theorem window_msg (D : Fin (4 * k) → Finset (Fin (4 * k)) → ℝ)
    (hmsg : ∀ T : Finset (Fin (4 * k)), 2 ≤ T.card → ∀ i A, i ∉ A → u.messageCost T i A ≤ D i A)
    (r : Fin k) (T : Finset (Fin k)) (hT : 2 ≤ T.card)
    (i : Fin k) (A : Finset (Fin k)) (hi : i ∉ A) :
    Prefix.mean (fun π => (u.window r π).messageCost T i A) ≤
      PermutationPrice.d D (A.card + r.val) := by
  have h := PermutationPrice.mean_price D (Prefix.before r A) (Prefix.after r i)
    (Prefix.after_notMem r A i hi)
  rw [Prefix.before_card] at h
  refine le_trans ?_ h.le
  apply Prefix.mean_le
  intro π
  rw [window, rekey_messageCost, Prefix.before_map]
  apply hmsg _ (by simpa only [card_map] using hT)
  change π.toEmbedding (Prefix.after r i) ∉ _
  rw [mem_map']
  exact Prefix.after_notMem r A i hi

/-- From a setup on 4k keys with a common price for all messages and a
total correlation bound, construct an actual setup on k keys with both
prefix profiles. The public random choice is made once for all targets. -/
theorem reduce_to_profiles (hk : 0 < k) (hu : u.Implements) (C : ℝ)
    (D : Fin (4 * k) → Finset (Fin (4 * k)) → ℝ)
    (hD : ∀ i A, i ∉ A → 0 ≤ D i A)
    (hmsg : ∀ T : Finset (Fin (4 * k)), 2 ≤ T.card → ∀ i A, i ∉ A → u.messageCost T i A ≤ D i A)
    (hsum : ∀ π : Equiv.Perm (Fin (4 * k)),
      (∑ i : Fin (4 * k), D (π i) ((Prefix.first (4 * k) i.val).map π.toEmbedding)) ≤
        225 * (4 * (k : ℝ)) * C)
    (htc : (∑ i, u.keyH {i}) - u.keyH univ ≤ (225 / 4 : ℝ) * C * (4 * (k : ℝ)) ^ 2) :
    ∃ v : Setup k, v.Implements ∧ Nonempty (v.Profiles C) := by
  obtain ⟨v, hv, hdep, hcost⟩ := UniformPrefix.mix_exists hk u.window (u.window_implements hu)
  refine ⟨v, hv, ⟨{
    d := PermutationPrice.d D
    h := Prefix.profile u.keyH
    d_nonneg := fun r _ => PermutationPrice.d_nonneg D hD r
    d_sum := PermutationPrice.sum_d_le D hsum
    h_decr := u.profile_decreasing
    h_sum := u.profile_total_loss.trans_le htc
    key_bound := ?_
    msg_bound := ?_
  }⟩⟩
  · intro i j hij A hi hj
    rw [hdep, ← Fin.sum_univ_eq_sum_range (fun r =>
      Prefix.profile u.keyH (A.card + r) - Prefix.profile u.keyH (A.card + r + 1))]
    exact div_le_div_of_nonneg_right
      (sum_le_sum (fun r _ => (u.window_dep r i j hij A hi hj).le)) (by positivity)
  · intro T hT i A hi
    rw [hcost, ← Fin.sum_univ_eq_sum_range (fun r => PermutationPrice.d D (A.card + r))]
    exact div_le_div_of_nonneg_right
      (sum_le_sum (fun r _ => u.window_msg D hmsg r T hT i A hi)) (by positivity)

end UniversalClique.Setup
