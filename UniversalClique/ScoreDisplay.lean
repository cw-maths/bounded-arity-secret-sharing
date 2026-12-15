module

public import UniversalClique.ScoreSymmetry
public import UniversalClique.PackedScores
public import UniversalClique.ScoreLength
public import UniversalClique.FinitePrediction

/-!
# Finite observations of the native likelihoods

The display records the score of each visible set, padding the remaining
coordinates by zero. The reference experiment admits role permutations.
The tilted experiment need not have those symmetries.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset
open scoped Classical

variable {n D : ℕ} {Ω : Type}

abbrev Display (n D : ℕ) := Finset (Role n D) → ℝ

def view (ℓ : Finset (Role n D) → Ω → ℝ) (U : Finset (Fin n)) (d : ℕ) (z : Ω) :
    Display n D := fun S => if Visible U d S then ℓ S z else 0

def Exchangeable (p : Ω → ℝ) (ℓ : Finset (Role n D) → Ω → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Role n D), ∃ σ : Ω ≃ Ω, (∀ z, p (σ z) = p z) ∧
    ∀ S z, ℓ S (σ z) = ℓ (S.map π.toEmbedding) z

variable (ℓ : Finset (Role n D) → Ω → ℝ) {U B : Finset (Fin n)} {d e : ℕ}

theorem view_at {S : Finset (Role n D)} (hv : Visible U d S) :
    Reads (view ℓ U d) (ℓ S) := by
  intro x y h
  simpa only [view, ite_eq_left hv] using congrFun h S

theorem view_mono (hd : d ≤ e) : Reads (view ℓ U e) (view ℓ U d) := by
  intro x y h
  funext S
  by_cases hv : Visible U d S
  · have hv' : Visible U e S :=
      ⟨hv.1,hv.2.1,fun r i hi => lt_of_lt_of_le (hv.2.2 r i hi) hd⟩
    simp only [view,ite_eq_left hv,view_at ℓ hv' x y h]
  simp only [view,ite_eq_right hv]

theorem read_map (π : Equiv.Perm (Role n D)) (σ : Ω ≃ Ω)
    (hσ : ∀ S z, ℓ S (σ z) = ℓ (S.map π.toEmbedding) z)
    (hv : ∀ S, Visible U d S → Visible B e (S.map π.toEmbedding)) :
    Reads (view ℓ B e) (view ℓ U d ∘ σ) := by
  intro x y h
  funext S
  by_cases hs : Visible U d S
  · simp only [Function.comp_apply,view,ite_eq_left hs,hσ,view_at ℓ (hv S hs) x y h]
  simp only [Function.comp_apply,view,ite_eq_right hs]

theorem score_swaps {p : Ω → ℝ} (hx : Exchangeable p ℓ)
    {t : ℕ} {S : Finset (Finset (Fin n))} (hp : Packing.IsPacking t S) (r : Fin D) :
    Swaps p (fun U => ℓ (native D U)) (view ℓ) S r.val := by
  intro U hu
  obtain ⟨σ,hpσ,hσ⟩ := hx (exchange U r)
  refine ⟨σ,hpσ,fun z => ?_,fun z => ?_,?_⟩
  · simp only [hσ,fix_native]
  · funext A
    by_cases hv : Visible U r.val A
    · simp only [view,ite_eq_left hv,hσ,fix_visible r hv]
    simp only [view,ite_eq_right hv]
  intro B hb hne
  refine ⟨?_, read_map ℓ _ σ hσ fun _ hv => expose_visible U r hv⟩
  intro x y h
  have hm := view_at ℓ (expose_native r (hp.2 U hu B hb hne)) x y h
  simp only [Function.comp_apply,hσ,hm]

end UniversalClique.FiniteScore
