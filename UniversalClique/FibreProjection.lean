module

public import UniversalClique.FibreTilt
public import UniversalClique.ScoreDisplay

/-!
# Projecting the tilt on ordinary roles

Under the reference law, revealing further ordinary keys does not change
the conditional law of the synthetic observations given the public data
and the chosen block. This lets us project the tilt even on a joint test
of the block and synthetic observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω Y : Type} [Fintype Ω] (p ν : Ω → ℝ)

theorem reads_ratio (h : Ω → Y) : Reads h (ratio p ν h) := by
  intro x y he
  simp only [ratio, he]

theorem tilt_pred (h : Ω → Y) (g : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) :
    (∑ z, tilt p ν h z * g z) = ∑ z, tilt p ν h z * pred p g h z := by
  have he := orthogonal p g h (ratio p ν h) hp (reads_ratio p ν h)
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) he
  unfold tilt
  ring

theorem fibre_projection (h k : Ω → Y)
    (hp : ∀ z, 0 ≤ p z) (hν : ∀ z, 0 ≤ ν z) (hd : ∀ z, 0 < ν z → 0 < p z)
    (g : Ω → ℝ) (he : ∀ z, 0 < p z → pred p g h z = pred p g k z) :
    (∑ z, tilt p ν h z * g z) = ∑ z, tilt p ν k z * g z := by
  rw [tilt_pred p ν h g hp,tilt_pred p ν k g hp,
    tilt_integral p ν h hp hν hd _ (reads_pred _ _ _),
    tilt_integral p ν k hp hν hd _ (reads_pred _ _ _)]
  refine sum_congr rfl fun z _ => ?_
  rcases (hν z).eq_or_lt with hz|hz
  · simp [← hz]
  rw [he z (hd z hz)]

variable {n D : ℕ}

def augmented (D : ℕ) (U : Finset (Fin n)) : Finset (Role n D) :=
  univ.filter fun x => ∀ i, x = Sum.inl i → i ∈ U

theorem augmented_sub {U : Finset (Fin n)} {S : Finset (Role n D)} (h : ordinary S ⊆ U) :
    S ⊆ augmented D U := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro i rfl
  exact h ((mem_ordinary i).mpr hx)

variable (a : Finset (Role n D) → Ω → Y)

/-- The equality in this conditional independence test is required only
on positive reference atoms. The observations include the public data. -/
def IndependentProbes : Prop :=
  ∀ (U : Finset (Fin n)) (g : Ω → ℝ), Reads (a (augmented D U)) g →
    ∀ z, 0 < p z → pred p g (a (native D univ)) z = pred p g (a (native D U)) z

def scores (S : Finset (Role n D)) := ratio p ν (a S)

theorem reads_augmented
    (hr : ∀ S T, S ⊆ T → Reads (a T) (a S))
    (U : Finset (Fin n)) (f : ℝ → Display n D → ℝ) :
    Reads (a (augmented D U)) (fun z =>
      f (scores p ν a (native D U) z) (view (scores p ν a) U D z)) := by
  intro x y h
  have r (S : Finset (Role n D)) (hs : ordinary S ⊆ U) :
      scores p ν a S x = scores p ν a S y :=
    reads_ratio p ν (a S) x y (hr S _ (augmented_sub hs) x y h)
  refine congrArg₂ f (r _ (by rw [ordinary_native])) ?_
  funext S
  by_cases hv : Visible U D S
  · simp only [view, ite_eq_left hv, r S hv.1]
  simp only [view, ite_eq_right hv]

end UniversalClique.FiniteScore
