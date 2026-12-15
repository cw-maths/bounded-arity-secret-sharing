module

public import UniversalClique.FiniteScore

/-!
# Equivariance of finite predictions

A permutation can relabel observed values while transporting the
partition into fibres. The mass of each fibre and the weighted sum
of its scores then agree, including on null fibres.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy
open scoped Classical

variable {Ω H K : Type} [Fintype Ω]

section

variable (p X Y : Ω → ℝ) (h : Ω → H) (k : Ω → K) (σ : Ω ≃ Ω)
  (hp : ∀ z, p (σ z) = p z) (hX : ∀ z, X (σ z) = Y z)
  (hh : ∀ z w, h (σ z) = h (σ w) ↔ k z = k w)

include hp hX hh

theorem pred_symmetry (z : Ω) : pred p X h (σ z) = pred p Y k z := by
  unfold pred Pool.mean marginal
  apply congrArg₂ (· / ·)
  · rw [← Equiv.sum_comp σ]
    simp only [hp, hX, hh]
  · rw [← Equiv.sum_comp σ]
    simp only [hp, hh]

theorem energy_symmetry : energy p X h = energy p Y k := by
  unfold energy
  rw [← Equiv.sum_comp σ]
  simp only [hp, pred_symmetry p X Y h k σ hp hX hh]

end

theorem pred_move (p X : Ω → ℝ) (h : Ω → H) (σ : Ω ≃ Ω)
    (hp : ∀ z, p (σ z) = p z) (z : Ω) :
    pred p X h (σ z) = pred p (X ∘ σ) (h ∘ σ) z :=
  pred_symmetry p X _ h _ σ hp (fun _ => rfl) (fun _ _ => Iff.rfl) z

end UniversalClique.FiniteScore
