module

public import UniversalClique.WideProfile
public import UniversalClique.KeyCost

/-!
# Conditional total correlation of any collection of keys

If every fresh pair has conditional mutual information at most C in
every context, a chain over the keys charges each unordered pair once.
The conditioning set may include every outsider to the selected clique.
-/

@[expose] public section

namespace UniversalClique.Setup

open Finset

variable {k : ℕ} (u : Setup k) {C : ℝ} (h : u.Within C)

include h in
/-- The incremental entropy of i drops by at most C per added key. -/
theorem key_increment_bound (i : Fin k) (A B : Finset (Fin k))
    (hab : Disjoint A B) (hi : i ∉ A ∪ B) :
    (u.keyH (insert i B) - u.keyH B) -
      (u.keyH (insert i (A ∪ B)) - u.keyH (A ∪ B)) ≤ C * A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih =>
    rw [disjoint_insert_left] at hab
    rw [insert_union, mem_insert, not_or] at hi
    have hp := h.1 i j hi.1 (A ∪ B) hi.2 (by simp [hj, hab.1])
    rw [u.dependence_eq] at hp
    rw [insert_union, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    linarith [ih hab.2 hi.2]

include h in
/-- TC(Y_A | Z, Y_B) in bits. Each pair in A contributes at most C. -/
theorem key_TC_bound (A B : Finset (Fin k)) (hab : Disjoint A B) :
    (∑ i ∈ A, (u.keyH (insert i B) - u.keyH B)) -
      (u.keyH (A ∪ B) - u.keyH B) ≤ C * A.card * (A.card - (1 : ℝ)) / 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at hab
    have hp := u.key_increment_bound h i A B hab.2 (by simp [hi, hab.1])
    rw [sum_insert hi, insert_union, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [ih hab.2]

include h in
/-- The sum of prior key correlation and activated message information
is the entropy expression used to bound the average divergence of the
two activated scores. A can be any set of observed keys. -/
theorem activated_information_bound (T : Finset (Fin k)) (ht : 2 ≤ T.card)
    (A B : Finset (Fin k)) (hab : Disjoint A B) :
    ((∑ i ∈ A, (u.keyH (insert i B) - u.keyH B)) - (u.keyH (A ∪ B) - u.keyH B)) +
      cmi u.μ (u.toDeal.view A) (u.msg T) (fun w => (u.secret w, u.givenKeys B w)) ≤
        C * A.card * (A.card - (1 : ℝ)) / 2 + C * A.card + 1 := by
  rw [add_assoc]
  exact add_le_add (u.key_TC_bound h A B hab)
    ((cmi_condition_le _ _ _ _ _ u.entropyFinite).trans
      (add_le_add (u.joint_message_bound h ht A B hab) u.toDeal.fair_entropy.le))

end UniversalClique.Setup
