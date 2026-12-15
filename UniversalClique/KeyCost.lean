module

public import UniversalClique.ConditionalTable
public import UniversalClique.Submodularity

/-!
# From per-key bounds to a whole-clique information budget

These are the finite-deal estimates underlying the comparison in (8).
All entropies and mutual informations in this file are measured in bits.
No bound is assumed on the length or entropy of a message.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

theorem Deal.fair_entropy {P : Type} (d : Deal P) :
    pmfEntropyReal (d.μ.map d.secret) = 1 := by
  rw [pmfEntropyReal_eq_sum]
  simp only [d.fair, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    sum_const, card_univ, Fintype.card_bool, Real.negMulLog_def]
  rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  have := log_two_pos
  rw [nsmul_eq_mul]
  push_cast
  field_simp
  ring

private theorem entropy_joint_real_le {Ω X Y : Type} (μ : PMF Ω) (x : Ω → X) (y : Ω → Y)
    (hμ : pmfEntropy μ ≠ ⊤) :
    pmfEntropyReal (μ.map (fun w => (x w, y w))) ≤
      pmfEntropyReal (μ.map x) + pmfEntropyReal (μ.map y) := by
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨pmfEntropy_map_ne_top μ x hμ, pmfEntropy_map_ne_top μ y hμ⟩)
    (joint_subadditive μ x y)
  rw [ENNReal.toReal_add (pmfEntropy_map_ne_top _ _ hμ) (pmfEntropy_map_ne_top _ _ hμ)] at hh
  exact hh

/-- Adding one more conditioning variable increases the cost by at
most its own entropy. -/
theorem cmi_condition_le {Ω X Y Z S : Type} (μ : PMF Ω) (x : Ω → X) (y : Ω → Y)
    (z : Ω → Z) (s : Ω → S) (hμ : pmfEntropy μ ≠ ⊤) :
    cmi μ x y (fun w => (s w, z w)) ≤ cmi μ x y z + pmfEntropyReal (μ.map s) := by
  have hx := nonneg_cmi μ x s z hμ
  have hy := entropy_joint_real_le μ s (fun w => (y w, z w)) hμ
  have he : pmfEntropyReal (μ.map (fun w => (s w, y w, z w))) =
      pmfEntropyReal (μ.map (fun w => (y w, s w, z w))) := by
    apply entropy_of_same_fibers μ hμ
    intro a b
    simp only [Prod.mk.injEq]
    tauto
  rw [he] at hy
  have hf : pmfEntropyReal (μ.map (fun w => (x w, y w, z w))) ≤
      pmfEntropyReal (μ.map (fun w => (x w, y w, s w, z w))) := by
    apply entropy_of_factor μ hμ
    intro a b
    simp only [Prod.mk.injEq]
    tauto
  unfold cmi at *
  linarith

namespace Setup

variable {k : ℕ} (u : Setup k)

/-- Remaining message entropy given the public information and a set of keys. -/
noncomputable def remaining (T B : Finset (Fin k)) : ℝ :=
  pmfEntropyReal (u.μ.map (fun w => (u.msg T w, u.givenKeys B w))) -
    pmfEntropyReal (u.μ.map (u.givenKeys B))

theorem messageCost_drop (T : Finset (Fin k)) (i : Fin k) (B : Finset (Fin k)) :
    u.messageCost T i B = u.remaining T B - u.remaining T (insert i B) := by
  have hx : pmfEntropyReal (u.μ.map (fun w => (u.share i w, u.givenKeys B w))) =
      pmfEntropyReal (u.μ.map (u.givenKeys (insert i B))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a b
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_insert]
    grind
  have hxy : pmfEntropyReal (u.μ.map (fun w => (u.share i w, u.msg T w, u.givenKeys B w))) =
      pmfEntropyReal (u.μ.map (fun w => (u.msg T w, u.givenKeys (insert i B) w))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a b
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_insert]
    grind
  unfold messageCost cmi remaining
  rw [hx, hxy]
  ring

theorem joint_cost_drop (T A B : Finset (Fin k)) :
    cmi u.μ (u.toDeal.view A) (u.msg T) (u.givenKeys B) =
      u.remaining T B - u.remaining T (A ∪ B) := by
  have hx : pmfEntropyReal (u.μ.map (fun w => (u.toDeal.view A w, u.givenKeys B w))) =
      pmfEntropyReal (u.μ.map (u.givenKeys (A ∪ B))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a b
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_union]
    grind
  have hxy : pmfEntropyReal (u.μ.map
      (fun w => (u.toDeal.view A w, u.msg T w, u.givenKeys B w))) =
      pmfEntropyReal (u.μ.map (fun w => (u.msg T w, u.givenKeys (A ∪ B) w))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a b
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_union]
    grind
  unfold cmi remaining
  rw [hx, hxy]
  ring

/-- Add the keys one at a time, paying the individual price in each fresh context. -/
theorem joint_message_bound {C : ℝ} (h : u.Within C)
    {T : Finset (Fin k)} (ht : 2 ≤ T.card) (A B : Finset (Fin k)) (hab : Disjoint A B) :
    cmi u.μ (u.toDeal.view A) (u.msg T) (u.givenKeys B) ≤ C * A.card := by
  rw [u.joint_cost_drop]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.disjoint_insert_left] at hab
    have he := h.2 T ht i (A ∪ B) (by simp [hi, hab.1])
    rw [u.messageCost_drop] at he
    rw [Finset.insert_union, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [ih hab.2]

/-- The entropy side of (8), including the possible cost of conditioning
on the bit. B may contain all outsiders. -/
theorem clique_conditioned_bound {C : ℝ} (h : u.Within C)
    {T : Finset (Fin k)} (ht : 2 ≤ T.card) (B : Finset (Fin k)) (hb : Disjoint T B) :
    cmi u.μ (u.toDeal.view T) (u.msg T) (fun w => (u.secret w, u.givenKeys B w))
      ≤ C * T.card + 1 := by
  exact (cmi_condition_le _ _ _ _ _ u.entropyFinite).trans
    (add_le_add (u.joint_message_bound h ht T B hb) u.toDeal.fair_entropy.le)

end Setup

end UniversalClique
