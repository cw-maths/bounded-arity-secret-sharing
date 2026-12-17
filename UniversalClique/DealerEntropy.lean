module

public import UniversalClique.JointFamily
public import UniversalClique.KeyCost

/-!
# The entropy cost of generating the shares

A discrete dealer input R suffices if the secret and R determine all
shares on the support. The lower bound needs no independence assumption.
-/

@[expose] public section
noncomputable section

namespace UniversalClique
open BoundedArity Finset
open scoped ENNReal

namespace Deal
variable {P : Type} [Fintype P] (d : Deal P)

def Generates {R : Type} (coins : d.Ω → R) : Prop :=
  ∃ enc : Bool → R → ∀ i : P, d.Alphabet i,
    ∀ w ∈ d.μ.support, ∀ i, enc (d.secret w) (coins w) i = d.share i w

theorem joint_le_coins {R : Type} (coins : d.Ω → R) (h : d.Generates coins) :
    d.joint ≤ 1 + pmfEntropy (d.μ.map coins) := by
  classical
  obtain ⟨enc,he⟩ := h
  let input := fun w => (d.secret w,coins w)
  let release := fun (x : Bool × R) (i : (univ : Finset P)) => enc x.1 x.2 i.val
  have hl : (d.μ.map input).map release = d.μ.map (d.view univ) := by
    rw [PMF.map_comp]
    ext v
    rw [PMF.map_apply, PMF.map_apply]
    apply tsum_congr
    intro w
    by_cases hw : w ∈ d.μ.support
    · have e : (release ∘ input) w = d.view univ w := funext fun i => he w hw i.val
      rw [e]
    · simp only [PMF.mem_support_iff, not_not] at hw
      simp [hw]
  have hb := joint_subadditive d.μ d.secret coins
  have hbit : pmfEntropy (d.μ.map d.secret) = 1 := (ENNReal.toReal_eq_one_iff _).mp d.fair_entropy
  rw [hbit] at hb
  unfold joint
  rw [← hl]
  exact (pmfEntropy_map_le _ _).trans hb

end Deal

end UniversalClique
