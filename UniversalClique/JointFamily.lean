module

public import UniversalClique.JointGreedy
public import UniversalClique.Consequences

/-!
# The lifted family at every size

Use a copy of the original rule at size N / 6. As in the original
construction, each extra participant is authorized alone.
-/

@[expose] public section
noncomputable section

namespace UniversalClique
open BoundedArity JointLift Finset
open scoped ENNReal

abbrev JointPeople (N : ℕ) := Players (People (N / 6)) ⊕ Fin (N % 6)

theorem card_jointPeople (N : ℕ) : Fintype.card (JointPeople N) = N := by
  rw [Fintype.card_sum, card_players, card_people, Fintype.card_fin]
  omega

set_option synthInstance.maxSize 1024

def jointFamily (N : ℕ) : Finset (JointPeople N) → Prop :=
  extend (rule (family (N / 6)))

def jointAccess (N : ℕ) (hn : 6 * (blockSize 2 + 1) ≤ N) : AccessStructure (JointPeople N) :=
  extendAccess (access (familyAccess (N / 6) (by omega)) (by rw [card_people]; omega))

theorem jointFamily_correct (N : ℕ) (hn : 6 * (blockSize 2 + 1) ≤ N) :
    (jointAccess N hn).Authorized = jointFamily N := rfl

theorem joint_restrict {P Q : Type} [Fintype P] [Fintype Q] (d : Deal (P ⊕ Q)) :
    (restrictDeal d).joint ≤ d.joint := by
  let project := fun (v : ∀ i : (univ : Finset (P ⊕ Q)), d.Alphabet i.val)
    (j : (univ : Finset P)) => v ⟨Sum.inl j.val,mem_univ _⟩
  have h := pmfEntropy_map_le (d.μ.map (d.view univ)) project
  rw [PMF.map_comp] at h
  exact h

theorem joint_of_average (hav : AverageGoal) (c : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : Deal (JointPeople N),
      d.Perfect (jointFamily N) → ↑(c * N ^ 2) < d.joint := by
  obtain ⟨n₀,hh⟩ := hav (c * 12 ^ 2 + 1)
  refine ⟨6 * (blockSize 2 + n₀ + 1), ?_⟩
  intro N hn d hd
  let n := N / 6
  have he : blockSize 2 ≤ n := by unfold n; omega
  have hn' : 0 < n := by unfold n; omega
  have hN : N ≤ 12 * n := by unfold n; omega
  have hbound : c * N ^ 2 < (c * 12 ^ 2 + 1) * n ^ 2 := by
    rw [add_mul, one_mul]
    apply lt_of_le_of_lt _ (Nat.lt_add_of_pos_right (by positivity))
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN 2)
  have hr : (restrictDeal d).Perfect (rule (familyAccess n he).Authorized) := perfect_restrict hd
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hbound)
    ((joint_of_total (familyAccess n he) (restrictDeal d) hr _ (hh n (by unfold n; omega))
      (by rw [card_people]; exact hn')).trans (joint_restrict d))

end UniversalClique
