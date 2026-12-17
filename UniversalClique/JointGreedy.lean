module

public import UniversalClique.JointCopy

/-!
# From a lower bound on total cost to a lower bound on joint entropy

At each step the sum of the fresh conditional increments is at least b.
Add one data position with increment at least b divided by the original
number of players. We keep the inequality scaled to avoid division.
-/

@[expose] public section
noncomputable section
namespace UniversalClique
open BoundedArity Finset
open scoped ENNReal

/-- Shannon entropy in bits of the single tuple of all physical shares. -/
def Deal.joint {P : Type} [Fintype P] (d : Deal P) : ℝ≥0∞ :=
  pmfEntropy (d.μ.map (d.view univ))

namespace JointLift

variable {P : Type} [Fintype P] [Encodable P] (a : AccessStructure P) (d : Deal (Players P))
  (hd : d.Perfect (rule a.Authorized)) (hμ : pmfEntropy d.μ ≠ ⊤)
  (b : ℕ) (hard : ∀ q : Deal P, q.Perfect a.Authorized → ↑b < q.total)

include hμ in
theorem gain (A : Start P) (i : P) :
    (charge d A i).toReal ≤
      d.H (earlier (insert (slot A i) A.val)) - d.H (earlier A.val) := by
  have hs : earlier A.val ⊆ base A := subset_union_left
  have hx : earlier A.val ⊆ insert (key A i) (earlier A.val) ∩ base A :=
    subset_inter (subset_insert _ _) hs
  have hh := d.H_submodular hμ (insert (key A i) (earlier A.val)) (base A)
  rw [insert_union, union_eq_right.mpr hs] at hh
  have he : earlier (insert (slot A i) A.val) = insert (key A i) (earlier A.val) :=
    image_insert _ _ _
  rw [he]
  linarith only [hh,d.H_mono hμ hx,(charge_eq d A hμ i).1]

include hμ hd hard in
theorem choose_next (A : Start P) :
    ∃ i : P, (b : ℝ) ≤ Fintype.card P *
      (d.H (earlier (insert (slot A i) A.val)) - d.H (earlier A.val)) := by
  have hne : 0 < Fintype.card P := Nat.zero_lt_of_lt A.property
  let := Fintype.card_pos_iff.mp hne
  have hfin : ∀ i ∈ (univ : Finset P), charge d A i ≠ ⊤ :=
    fun i _ => (charge_eq d A hμ i).2
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
    (charge_sum a d hd A b hard)
  rw [ENNReal.toReal_natCast, ENNReal.toReal_sum hfin] at h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (charge d A i).toReal) univ_nonempty
  refine ⟨i,h.trans ?_⟩
  calc
    _ ≤ ∑ _j : P, (d.H (earlier (insert (slot A i) A.val)) - d.H (earlier A.val)) :=
      sum_le_sum fun j hj => (hi j hj).trans (gain d hμ A i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

include hμ hd hard in
theorem grow (t : ℕ) (ht : t ≤ Fintype.card P) :
    ∃ A : Finset (Data P), A.card = t ∧ (t : ℝ) * b ≤ Fintype.card P * d.H (earlier A) := by
  induction t with
  | zero =>
    refine ⟨∅,card_empty,?_⟩
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  | succ t ih =>
    obtain ⟨S,hs,h⟩ := ih (by omega)
    let A : Start P := ⟨S,by omega⟩
    obtain ⟨i,hi⟩ := choose_next a d hd hμ b hard A
    refine ⟨insert (slot A i) A.val, (card_insert_of_notMem (fresh A i)).trans
      (congrArg Nat.succ hs), ?_⟩
    change (t : ℝ) * b ≤ Fintype.card P * d.H (earlier A.val) at h
    rw [Nat.cast_succ]
    linarith only [hi,h]

include hd hard in
/-- A threshold for total marginal entropy on any nonempty access structure
gives the same weak threshold for joint entropy on six times as many players. -/
theorem joint_of_total (hp : 0 < Fintype.card P) : ↑b ≤ d.joint := by
  by_cases hf : d.joint = ⊤
  · rw [hf]; exact le_top
  have hcan : pmfEntropy d.canonical.μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨pmfEntropy_ne_top (d.μ.map d.secret),hf⟩) (joint_subadditive d.μ d.secret (d.view univ))
  obtain ⟨S,_,h⟩ := grow a d.canonical (d.canonical_perfect hd) hcan b hard _ le_rfl
  have hl := (le_of_mul_le_mul_left h (by exact_mod_cast hp : (0:ℝ) < Fintype.card P)).trans
    (d.canonical.H_mono hcan (subset_univ _))
  have he : d.canonical.H univ = d.joint.toReal := by
    unfold Deal.H pmfEntropyReal Deal.joint
    change (pmfEntropy ((d.μ.map d.record).map _)).toReal = _
    erw [PMF.map_comp]
    rfl
  rw [he] at hl
  exact (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hf).mp (by simpa using hl)

end JointLift
end UniversalClique
