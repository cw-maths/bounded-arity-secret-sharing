module

public import UniversalClique.Mixture
public import UniversalClique.ConditionalTable

/-!
# Conditioning a discrete dealer on a public observation

The law on null fibres is arbitrary and always receives weight zero.
The entropy identity is in the extended nonnegative reals.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.JointLift
open BoundedArity
open scoped ENNReal Classical

variable {Ω Z Y : Type} (μ : PMF Ω) (f : Ω → Z)

def given (z : Z) : PMF Ω :=
  if h : μ.map f z = 0 then μ else
    ⟨fun w => (if z = f w then μ w else 0) * (μ.map f z)⁻¹, by
      apply CompleteLattice.summable.hasSum_iff.mpr
      rw [ENNReal.tsum_mul_right, ← PMF.map_apply]
      exact ENNReal.mul_inv_cancel h ((μ.map f).apply_ne_top z)⟩

theorem given_support (z : Z) (hz : μ.map f z ≠ 0) (w : Ω)
    (hw : w ∈ (given μ f z).support) : w ∈ μ.support ∧ f w = z := by
  erw [PMF.mem_support_iff, given, dite_eq_right hz] at hw
  change (if z = f w then μ w else 0) * (μ.map f z)⁻¹ ≠ 0 at hw
  split_ifs at hw with he
  · exact ⟨(μ.mem_support_iff w).mpr (fun h => hw (by rw [h, zero_mul])), he.symm⟩
  · simp at hw

theorem given_weight (z : Z) (w : Ω) :
    μ.map f z * given μ f z w = if z = f w then μ w else 0 := by
  by_cases hz : μ.map f z = 0
  · rw [hz, zero_mul]
    split_ifs with he
    · subst z
      exact le_antisymm bot_le ((pmf_apply_le_map μ f w).trans hz.le)
    · rfl
  erw [given, dite_eq_right hz]
  change μ.map f z * (_ * (μ.map f z)⁻¹) = _
  rw [mul_left_comm, ENNReal.mul_inv_cancel hz ((μ.map f).apply_ne_top z), mul_one]

theorem given_map (g : Ω → Y) (z : Z) (y : Y) :
    μ.map f z * (given μ f z).map g y = μ.map (fun w => (f w, g w)) (z,y) := by
  rw [PMF.map_apply g (given μ f z) y, ← ENNReal.tsum_mul_left,
    PMF.map_apply (fun w => (f w, g w)) μ (z,y)]
  apply tsum_congr
  intro w
  simp only [mul_ite, mul_zero, given_weight, Prod.mk.injEq]
  split_ifs <;> tauto

theorem given_entropy (g : Ω → Y) :
    pmfEntropy (μ.map (fun w => (f w, g w))) =
      pmfEntropy (μ.map f) + ∑' z, μ.map f z * pmfEntropy ((given μ f z).map g) := by
  let r : PMF (Σ _ : Z, Y) := taggedLaw (μ.map f) (fun z => (given μ f z).map g)
  refine Eq.trans (b := pmfEntropy r) ?_ (taggedLaw_entropy _ _)
  unfold pmfEntropy
  rw [tsum_prod (f := fun z y => pmfEntropyTerm (μ.map (fun w => (f w, g w)) (z,y))),
    tsum_sigma']
  exact tsum_congr fun z => tsum_congr fun y =>
    congrArg pmfEntropyTerm ((given_map μ f g z y).symm.trans
      (taggedLaw_apply (μ.map f) (fun a => (given μ f a).map g) z y).symm)

/-- Conditioning preserves privacy whenever the joint view was private. -/
theorem given_private (s : Ω → Bool) (g : Ω → Y)
    (hp : Private μ s (fun w => (f w, g w))) (z : Z) (hz : μ.map f z ≠ 0) :
    Private (given μ f z) s g := by
  apply (private_iff_atoms _ _ _).mpr
  intro y
  have e := (private_iff_atoms _ _ _).mp hp (z,y)
  apply (ENNReal.mul_right_inj hz ((μ.map f).apply_ne_top z)).mp
  rw [given_map, given_map]
  simpa only [PMF.map_apply, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using e

theorem given_fair (s : Ω → Bool) (hp : Private μ s f)
    (z : Z) (hz : μ.map f z ≠ 0) (b : Bool) :
    (given μ f z).map s b = 1 / 2 := by
  let p := (given μ f z).map s
  have eq : p false = p true := by
    apply (ENNReal.mul_right_inj hz ((μ.map f).apply_ne_top z)).mp
    dsimp [p]
    rw [given_map, given_map]
    simpa only [PMF.map_apply, Prod.mk.injEq, and_comm] using
      (private_iff_atoms _ _ _).mp hp z
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, eq, ← two_mul] at h
  change p b = _
  cases b <;> rw [← h, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  exact eq

end UniversalClique.JointLift
