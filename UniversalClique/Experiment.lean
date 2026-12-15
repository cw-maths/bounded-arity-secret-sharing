module

public import UniversalClique.Banks
public import UniversalClique.PhysicalProfile
public import UniversalClique.SelectedData
public import UniversalClique.UniformOffset

/-!
# The wide experiment with all key holders, selectors and helpers

A plan fixes the stage and one lower set in each helper bank. It also
specifies two fresh helpers for every possible address. The public choices
of offsets and group are uniform and independent of the plan. We prove the
privacy and recovery tests and the conditional total correlation estimate
for *every* finite public distribution of plans. Only the message price
still constrains the choice of this distribution.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset SubmodularBudget PhysicalBudget
open scoped ENNReal

variable {k : ℕ}

/-- This is a plan for selecting indices, with no access to share values. -/
structure HelperPlan (code : Codec k) where
  stage : Stage k
  lower : Bool → Finset (Helper k)
  left : Offset k → Finset (Row k) → Helper k
  right : Offset k → Finset (Row k) → Helper k
  size : ∀ side, (lower side).card + 1 = threshold stage
  freshLeft : ∀ j T, left j T ∉ lower false
  freshRight : ∀ j T, right j T ∉ lower true
  hits : ∀ j T, code (residue (insert (left j T) (lower false)),
    residue (insert (right j T) (lower true))) = (j, T)

namespace HelperPlan

/-- Feasibility of the purely combinatorial constraints, without any price estimate. -/
theorem exists_stage (code : Codec k) (hk : 2 ≤ k) (i : Stage k) :
    ∃ a : HelperPlan code, a.stage = i := by
  obtain ⟨H, hcard, hfree⟩ := exists_lower_helpers hk i
  choose f hf hz using hfree.adjust
  refine ⟨⟨i, fun _ => H, fun j T => f (code.symm (j, T)).1,
    fun j T => f (code.symm (j, T)).2, fun _ => hcard, fun _ _ => hf _,
    fun _ _ => hf _, ?_⟩, rfl⟩
  intro j T
  simp only [hz, Prod.mk.eta, Equiv.apply_symm_apply]

variable {code : Codec k} (a : HelperPlan code)
  (d : Deal (Participant k)) (hf : pmfEntropy d.μ ≠ ⊤)

/-- Fixed choices. Exactly the previously selected data, guards, selector
and lower helpers are public before any message. -/
def component (s : Row k → Offset k) (j : Offset k) : Setup (rows k) :=
  readSetup d hf (bankPublic s a.stage a.lower (prior s j)) (site s j)
    (fun T => helper false (a.left j T)) (fun T => helper true (a.right j T))

theorem component_implements (hd : d.Perfect (authorized code))
    (s : Row k → Offset k) (j : Offset k) : (a.component d hf s j).Implements :=
  banks_implements code d hf hd s a.stage j a.lower (prior s j) (a.left j) (a.right j)
    (prior_data s j) (site_not_prior s j) a.size (a.freshLeft j) (a.freshRight j) (a.hits j)

def base : Finset (Participant k) :=
  insert (selector a.stage) ((a.lower false).image (helper false) ∪
    (a.lower true).image (helper true))

/-- Identify the actual conditional total correlation at a fixed position
with the expression charged in the row and guard calculation. -/
theorem component_tc (s : Row k → Offset k) (j : Offset k) :
    (∑ p, (a.component d hf s j).keyH {p}) - (a.component d hf s j).keyH univ =
      tc (d.condH a.base) dataAt (univ.image (fun p => guardAt p (s p))) (pos s j.val) := by
  rw [tc, advance_eq]
  congr 1
  · apply sum_congr rfl
    intro p _
    rw [component, readSetup_keyH, image_singleton, incr, dataAt_pos]
    simp only [bankPublic, prior, Deal.condH, base, singleton_union, insert_union]
    ring
  · rw [component, readSetup_keyH]
    simp only [bankPublic, prior, Deal.condH, base, union_assoc]
    ring

/-- The offset vector and group are sampled uniformly for this plan. -/
noncomputable def randomPosition : Setup (rows k) :=
  Setup.mix (positions k) (fun x => a.component d hf x.1 x.2)

theorem randomPosition_tc (c : ℕ) (low : d.total ≤ ↑(c * blockSize k ^ 2)) :
    (∑ p, (a.randomPosition d hf).keyH {p}) - (a.randomPosition d hf).keyH univ ≤
      (225 / 4 : ℝ) * c * (4 * (k : ℝ)) ^ 2 := by
  rw [randomPosition, Setup.mix_TC, positions_mean]
  simp only [component_tc]
  exact conditional_budget d hf a.base c low

variable {I : Type} [Fintype I] (p : PMF I) (f : I → HelperPlan code)

/-- Average also over publicly observed plans. -/
noncomputable def experiment : Setup (rows k) :=
  Setup.mix p (fun i => (f i).randomPosition d hf)

theorem experiment_implements (hd : d.Perfect (authorized code)) :
    (experiment d hf p f).Implements :=
  Setup.mix_implements _ _ fun i =>
    Setup.mix_implements _ _ fun x => (f i).component_implements d hf hd x.1 x.2

theorem experiment_tc (c : ℕ) (low : d.total ≤ ↑(c * blockSize k ^ 2)) :
    (∑ j, (experiment d hf p f).keyH {j}) - (experiment d hf p f).keyH univ ≤
      (225 / 4 : ℝ) * c * (4 * (k : ℝ)) ^ 2 := by
  rw [experiment, Setup.mix_TC]
  have hsum : (∑ i, (p i).toReal) = 1 := by
    have hp := p.tsum_coe
    rw [tsum_fintype] at hp
    rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i), hp, ENNReal.toReal_one]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((f i).randomPosition_tc d hf c low) ENNReal.toReal_nonneg) ?_
  rw [← sum_mul, hsum, one_mul]

end HelperPlan

end UniversalClique
