module

public import UniversalClique.ScoreDisplay

/-!
# Hypotheses for a finite approximation of the native scores

The law q on ordinary roles projects to the one-block tilt on observations
of the block and any synthetic roles. The reference p admits all role
permutations. Neither law needs a bound on its number of atoms.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy
open scoped Classical

variable {n D : ℕ} {Ω : Type} [Fintype Ω]

structure Experiment (t : ℕ) (C M : ℝ) (p q : Ω → ℝ)
    (ℓ : Finset (Role n D) → Ω → ℝ) : Prop where
  p_nonneg : ∀ z, 0 ≤ p z
  p_sum : ∑ z, p z = 1
  q_nonneg : ∀ z, 0 ≤ q z
  q_sum : ∑ z, q z = 1
  dom : ∀ z, 0 < q z → 0 < p z
  cost : kl q p ≤ C * (n : ℝ)^2
  symm : Exchangeable p ℓ
  nonneg : ∀ S z, 0 ≤ ℓ S z
  norm : ∀ U : Finset (Fin n), U.card = t → ∑ z, p z * ℓ (native D U) z = 1
  local_cost : ∀ U : Finset (Fin n), U.card = t →
    ∑ z, p z * ℓ (native D U) z * Real.log (ℓ (native D U) z) ≤ M
  proj : ∀ U : Finset (Fin n), U.card = t → ∀ f : ℝ → Display n D → ℝ,
    (∑ z, q z * f (ℓ (native D U) z) (view ℓ U D z)) =
      ∑ z, p z * (ℓ (native D U) z * f (ℓ (native D U) z) (view ℓ U D z))

def rounded (r : ℝ → ℝ) (ℓ : Finset (Role n D) → Ω → ℝ)
    (S : Finset (Role n D)) (z : Ω) := r (ℓ S z)

variable {t : ℕ} {C M : ℝ} {p q : Ω → ℝ} {ℓ : Finset (Role n D) → Ω → ℝ}
  (a : Experiment t C M p q ℓ) (r : ℝ → ℝ)

include a in
theorem Experiment.round_symm : Exchangeable p (rounded r ℓ) := by
  intro π
  obtain ⟨σ,hp,hσ⟩ := a.symm π
  exact ⟨σ,hp,fun S z => congrArg r (hσ S z)⟩

include a in
theorem Experiment.round_proj (U : Finset (Fin n)) (hu : U.card = t) (d : Fin D)
    (f : ℝ → ℝ → Display n D → ℝ) :
    (∑ z, q z * f (ℓ (native D U) z) (rounded r ℓ (native D U) z)
      (view (rounded r ℓ) U d.val z)) =
    ∑ z, p z * (ℓ (native D U) z * f (ℓ (native D U) z) (rounded r ℓ (native D U) z)
      (view (rounded r ℓ) U d.val z)) := by
  let g (x : Display n D) : Display n D := fun S => if Visible U d.val S then r (x S) else 0
  have he (z : Ω) : g (view ℓ U D z) = view (rounded r ℓ) U d.val z := by
    funext S
    by_cases hv : Visible U d.val S
    · have hv' : Visible U D S :=
        ⟨hv.1,hv.2.1,fun b i hi => lt_trans (hv.2.2 b i hi) d.isLt⟩
      simp only [g,view,ite_eq_left hv,ite_eq_left hv',rounded]
    simp only [g,view,ite_eq_right hv]
  simpa only [he,rounded] using a.proj U hu (fun x y => f x (r x) (g y))

/-- An estimate from one block suffices for every block of the same size.
Only the reference needs to be invariant in this argument. -/
theorem transport {L : Finset (Role n D) → Ω → ℝ} (hx : Exchangeable p L)
    {U B : Finset (Fin n)} (he : U.card = B.card) (d : Fin D) {ε : ℝ}
    (f : Ω → ℝ) (hr : Reads (view (rounded r L) U d.val) f)
    (herr : (∑ z, p z * |L (native D U) z - f z|) ≤ ε) :
    ∃ g : Ω → ℝ, Reads (view (rounded r L) B D) g ∧
      (∑ z, p z * |L (native D B) z - g z|) ≤ ε := by
  obtain ⟨π,hπ,hview⟩ := relabel (D := D) he
  obtain ⟨σ,hpσ,hσ⟩ := hx π
  refine ⟨f ∘ σ,?_,?_⟩
  · have rm := read_map (rounded r L) π σ
      (fun S z => congrArg r (hσ S z)) (hview d.val)
    intro x y h
    exact hr _ _ (rm x y (view_mono (rounded r L) d.isLt.le x y h))
  rw [← Equiv.sum_comp σ (fun z => p z * |L (native D U) z - f z|)] at herr
  simpa only [hpσ,hσ,hπ,Function.comp_apply] using herr

end UniversalClique.FiniteScore
