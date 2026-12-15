module

public import UniversalClique.FibreTilt
public import UniversalClique.ScoreDisplay

/-!
# From symmetry of observation fibres to exchangeability of scores

Roles may be renamed in both finite laws. The observation values
themselves can change under a renaming. Only equality of observations
has to be transported. The two masses of every observed fibre are
then preserved, so the likelihood ratio is transported exactly.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy
open scoped Classical

variable {Ω Y : Type} {n D : ℕ}

def Symmetric (p ν : Ω → ℝ) (a : Finset (Role n D) → Ω → Y) : Prop :=
  ∀ π : Equiv.Perm (Role n D), ∃ σ : Ω ≃ Ω,
    (∀ z, p (σ z) = p z) ∧ (∀ z, ν (σ z) = ν z) ∧
    ∀ S x y, a S (σ x) = a S (σ y) ↔ a (S.map π.toEmbedding) x = a (S.map π.toEmbedding) y

theorem Symmetric.exchangeable [Fintype Ω] {p ν : Ω → ℝ} {a : Finset (Role n D) → Ω → Y}
    (hs : Symmetric p ν a) : Exchangeable p (fun S => ratio p ν (a S)) := by
  intro π
  obtain ⟨σ,hp,hν,ha⟩ := hs π
  refine ⟨σ,hp,fun S z => ?_⟩
  have mass (q : Ω → ℝ) (hq : ∀ x, q (σ x) = q x) :
      marginal q (a S) (a S (σ z)) =
        marginal q (a (S.map π.toEmbedding)) (a (S.map π.toEmbedding) z) := by
    unfold marginal
    rw [← Equiv.sum_comp σ]
    simp only [ha, hq]
  exact congrArg₂ (· / ·) (mass ν hν) (mass p hp)

end UniversalClique.FiniteScore
