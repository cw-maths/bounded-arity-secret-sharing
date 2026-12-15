module

public import UniversalClique.WalkAverage
public import UniversalClique.WalkTelescope

/-!
# From the one-step walk estimate to the price bound

The target may vary with the exposed position. After applying the
pointwise estimate we sum over the full sample space, where the same
walk is used at every step and all shifts of the endpoints have canceled.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset

theorem plans_of_charge {k : ℕ} (hk : 2 ≤ k)
    (hgood : Fintype.card (Sample k) ≤ 2 * (good k).card)
    (F : Stage k → ↥(good k) → HelperPlan (canonicalCodec k))
    (hcharge : ∀ (H : Finset (Participant k) → ℝ), Monotone H →
      (∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B) →
      ∀ (s : Row k → Offset k) (π : Equiv.Perm (Row k)) (i : Stage k) (j : Offset k)
        (r : Row k) (T : Finset (Row k)),
        (∑ w : ↥(good k), (F i w).charge H s j T (π r)
          ((Prefix.first (rows k) r.val).map π.toEmbedding)) ≤
          ∑ w : Sample k, tally H s π w i j r) :
    ∃ (n : ℕ) (p : PMF (Fin n)) (f : Fin n → HelperPlan (canonicalCodec k)),
      ∀ H : Finset (Participant k) → ℝ, H ∅ = 0 → Monotone H →
      (∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B) →
      ∀ c : ℕ, (∑ x, H {x}) ≤ (c : ℝ) * (blockSize k : ℝ)^2 →
      ∀ (π : Equiv.Perm (Row k)) (T : Row k → Finset (Row k)),
        (∑ i, HelperPlan.price p f H (T i) (π i)
          ((Prefix.first (rows k) i.val).map π.toEmbedding)) ≤ 225 * (4 * (k : ℝ)) * c := by
  obtain ⟨n, p, f, havg⟩ := average_plans hk hgood F
  refine ⟨n, p, f, ?_⟩
  intro H hz hm hsub c hc π T
  apply havg
  intro s
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun r _ =>
    hcharge H hm hsub s π i j r (T r)).trans ?_
  have he (i : Stage k) :
      (∑ j : Offset k, ∑ r : Row k, ∑ w : Sample k, tally H s π w i j r) =
        ∑ w : Sample k, ∑ j : Offset k, ∑ r : Row k, tally H s π w i j r := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum fun w _ => (tally_sum H hz hm hsub s π w).trans hc).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end UniversalClique.Walk
