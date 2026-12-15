module

public import UniversalClique.MixtureCost
public import UniversalClique.Prefix

/-!
# Conditional entropy profile of the full set of keys

For a setup with b keys we condition on its public observation throughout.
A uniformly permuted pair of fresh positions has expected conditional
mutual information equal to a drop in the profile of incremental entropy.
-/

@[expose] public section

namespace UniversalClique.Setup

open BoundedArity Finset

variable {b : ℕ} (u : Setup b)

/-- H(Y_A | Z) in bits. The public observation is part of every context. -/
noncomputable def keyH (A : Finset (Fin b)) : ℝ :=
  pmfEntropyReal (u.μ.map (u.givenKeys A)) - pmfEntropyReal (u.μ.map u.z)

theorem keyH_empty : u.keyH ∅ = 0 := by
  apply sub_eq_zero.mpr
  apply entropy_of_same_fibers u.μ u.entropyFinite
  intro a c
  simp [givenKeys, Deal.view_eq_iff]

theorem keyH_mono : Monotone u.keyH := by
  intro A B h
  refine sub_le_sub ?_ le_rfl
  apply entropy_of_factor u.μ u.entropyFinite
  intro a c
  simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff]
  exact fun e => ⟨e.1, fun i hi => e.2 i (h hi)⟩

theorem keyH_submodular (A B : Finset (Fin b)) :
    u.keyH (A ∪ B) + u.keyH (A ∩ B) ≤ u.keyH A + u.keyH B := by
  have hh := nonneg_cmi u.μ (u.toDeal.view A) (u.toDeal.view B)
    (u.givenKeys (A ∩ B)) u.entropyFinite
  have h1 : pmfEntropyReal (u.μ.map (fun w => (u.toDeal.view A w, u.givenKeys (A ∩ B) w))) =
      pmfEntropyReal (u.μ.map (u.givenKeys A)) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a c
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_inter]
    grind
  have h2 : pmfEntropyReal (u.μ.map (fun w => (u.toDeal.view B w, u.givenKeys (A ∩ B) w))) =
      pmfEntropyReal (u.μ.map (u.givenKeys B)) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a c
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_inter]
    grind
  have h3 : pmfEntropyReal (u.μ.map
      (fun w => (u.toDeal.view A w, u.toDeal.view B w, u.givenKeys (A ∩ B) w))) =
      pmfEntropyReal (u.μ.map (u.givenKeys (A ∪ B))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a c
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_union, mem_inter]
    grind
  unfold cmi at hh
  rw [h1, h2, h3] at hh
  unfold keyH
  linarith

theorem dependence_eq (i j : Fin b) (A : Finset (Fin b)) :
    u.dependence i j A =
      (u.keyH (insert i A) - u.keyH A) -
        (u.keyH (insert i (insert j A)) - u.keyH (insert j A)) := by
  have hx (k : Fin b) :
      pmfEntropyReal (u.μ.map (fun w => (u.share k w, u.givenKeys A w))) =
        pmfEntropyReal (u.μ.map (u.givenKeys (insert k A))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a c
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_insert]
    grind
  have hxy :
      pmfEntropyReal (u.μ.map (fun w => (u.share i w, u.share j w, u.givenKeys A w))) =
        pmfEntropyReal (u.μ.map (u.givenKeys (insert i (insert j A)))) := by
    apply entropy_of_same_fibers u.μ u.entropyFinite
    intro a c
    simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff, mem_insert]
    grind
  unfold dependence cmi keyH
  rw [hx i, hx j, hxy]
  ring

/-- The mean price for two different positions outside A depends only on
the number of keys already known. -/
theorem mean_dependence (A : Finset (Fin b)) (i j : Fin b)
    (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    Prefix.mean (fun π => u.dependence (π i) (π j) (A.map π.toEmbedding)) =
      Prefix.profile u.keyH A.card - Prefix.profile u.keyH (A.card + 1) := by
  simpa only [map_insert, Equiv.coe_toEmbedding, dependence_eq] using
    Prefix.mean_pair u.keyH A i j hi hj hij

theorem profile_decreasing (r : ℕ) (hr : r < b) :
    Prefix.profile u.keyH (r + 1) ≤ Prefix.profile u.keyH r :=
  Prefix.profile_decreasing u.keyH u.keyH_mono u.keyH_submodular r hr

theorem profile_total_loss :
    (∑ r ∈ range b, (Prefix.profile u.keyH 0 - Prefix.profile u.keyH r)) =
      (∑ i : Fin b, u.keyH {i}) - u.keyH univ :=
  Prefix.total_loss u.keyH u.keyH_empty

end UniversalClique.Setup
