module

public import UniversalClique.Occupancy
public import UniversalClique.WalkPlan
public import UniversalClique.WalkCharge
public import UniversalClique.WalkCombine

/-!
# The complete physical reduction to a universal clique obstruction

The same distribution of plans works for every monotone submodular
function and every list of targets. Each individual charge uses its own
permutation of the upper endpoints. The common sum is independent of
these permutations and telescopes on the original sample space.
-/

@[expose] public section

namespace UniversalClique

open Finset PhysicalBudget Walk

namespace Walk

variable {k : ℕ}

/-- Identify the actual charge with the difference of the key's increments
before and after adjoining the two chosen helper participants. -/
theorem actual_charge (a : HelperPlan (canonicalCodec k))
    (H : Finset (Participant k) → ℝ) (s : Row k → Offset k) (π : Equiv.Perm (Row k))
    (i : Stage k) (j : Offset k) (r : Row k) (T : Finset (Row k))
    (w : Sample k) (hs : a.stage = i) (hb : banks a.lower = endpoint i.val w) :
    a.charge H s j T (π r) ((Prefix.first (rows k) r.val).map π.toEmbedding) =
      let B := priorView s π i j r
      let x := site s j (π r)
      let L := endpoint i.val w
      let R := insert (helper false (a.left j T)) (insert (helper true (a.right j T)) L)
      (H (insert x (B ∪ L)) - H (B ∪ L)) - (H (insert x (B ∪ R)) - H (B ∪ R)) := by
  have he : bankPublic s a.stage a.lower (prior s j) ∪
      ((Prefix.first (rows k) r.val).map π.toEmbedding).image (site s j) =
      priorView s π i j r ∪ endpoint i.val w := by
    rw [← hb, hs]
    ext z
    simp only [bankPublic, priorView, banks, mem_insert, mem_union, mem_singleton]
    tauto
  unfold HelperPlan.charge
  dsimp only
  rw [he, union_insert, union_insert]
  rw [insert_comm (site s j (π r)) (helper false _), insert_comm (site s j (π r)) (helper true _)]
  ring

end Walk

/-- The finite helper inequality holds from k = 2 onwards. -/
theorem message_budget : MessageBudget := by
  refine ⟨2, ?_⟩
  intro k hk
  choose F hs hb hm using fun (i : Stage k) (w : ↥(good k)) => plan_exists i w
  refine plans_of_charge hk (good_half hk) F ?_
  intro H hmono hsub s π i j r T
  let R := fun w : ↥(good k) =>
    insert (helper false ((F i w).left j T)) (insert (helper true ((F i w).right j T))
      (endpoint i.val w.val))
  have hLR (w : ↥(good k)) : endpoint i.val w.val ⊆ R w :=
    (subset_insert _ _).trans (subset_insert _ _)
  have hRU (w : ↥(good k)) : R w ⊆ endpoint (i.val + 1) (shuffle i j T w.val) :=
    insert_subset (hm i w j T).1 (insert_subset (hm i w j T).2 (shuffle_contains i j T w.val))
  refine le_trans (le_of_eq ?_) (walk_charge H hmono hsub (good k) (endpoint i.val)
    (endpoint (i.val+1)) (shuffle i j T) R (priorView s π i j r) (site s j (π r))
    (shuffle_contains i j T) hLR hRU)
  exact sum_congr rfl fun w _ => actual_charge (F i w) H s π i j r T w.val (hs i w) (hb i w)

/-- A low total cost on the explicit physical family supplies simultaneous
profiles for one setup. This implication has no unproved inputs. -/
theorem physical_to_profiles : PhysicalToProfiles :=
  profiles_of_message_budget message_budget

/-- A statement directly about the original deal, with no finite entropy
hypothesis on the dealer's underlying source of randomness. -/
theorem common_setup_from_physical :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ c : ℕ, ∀ d : Deal (Participant k),
      d.Perfect (authorized (canonicalCodec k)) →
      d.total ≤ ↑(c * blockSize k ^ 2) →
      ∃ u : Setup k, u.Implements ∧ u.Within (900 * (c : ℝ)) := by
  obtain ⟨k₀, h⟩ := physical_to_profiles
  refine ⟨max k₀ 2, ?_⟩
  intro k hk c d hd low
  have hf := d.canonical_finite (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) low)
  obtain ⟨u, hi, ⟨p⟩⟩ := h k (by omega) c d.canonical hf
    (d.canonical_perfect hd) (by rw [d.canonical_total]; exact low)
  exact ⟨u, hi, u.within_of_profiles (by omega) (by positivity) p⟩

/-- One open input remains in each of these two theorems. -/
theorem average_of_obstruction (obstruction : CliqueObstruction) : AverageGoal :=
  average_of_profiles_and_obstruction physical_to_profiles obstruction

theorem maximum_of_obstruction (obstruction : CliqueObstruction) : MaximumGoal :=
  maximum_of_average (average_of_obstruction obstruction)

end UniversalClique
