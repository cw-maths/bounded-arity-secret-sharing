module

public import UniversalClique.FibreProjection
public import UniversalClique.ScoreEquivariance
public import UniversalClique.ScoreApproximation

/-!
# Finite likelihood approximation from two laws on raw observations

Each set S observes the public data and the keys in S. The reference
law has independent probes, while the native law can correlate the keys.
We derive the score projection, normalization, symmetry and cost bounds
for the specific tilt by the likelihood of all ordinary keys.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset

variable {Ω Y : Type} [Fintype Ω] [Fintype Y] {n D : ℕ}

structure Native (C : ℝ) (p ν : Ω → ℝ) (a : Finset (Role n D) → Ω → Y) : Prop where
  p_nonneg : ∀ z, 0 ≤ p z
  p_sum : ∑ z, p z = 1
  ν_nonneg : ∀ z, 0 ≤ ν z
  ν_sum : ∑ z, ν z = 1
  dom : ∀ z, 0 < ν z → 0 < p z
  restrict : ∀ S T, S ⊆ T → Reads (a T) (a S)
  symm : Symmetric p ν a
  probes : IndependentProbes p a
  cost : ∀ S, kl (marginal ν (a S)) (marginal p (a S)) ≤ C * (S.card : ℝ)^2

theorem Native.experiment {C : ℝ} {p ν : Ω → ℝ} {a : Finset (Role n D) → Ω → Y}
    (b : Native C p ν a) (t : ℕ) :
    Experiment t C (C * (t : ℝ)^2) p (tilt p ν (a (native D univ))) (scores p ν a) := by
  have hn (S z) : 0 ≤ scores p ν a S z :=
    div_nonneg (marginal_nonneg b.ν_nonneg _ _) (marginal_nonneg b.p_nonneg _ _)
  have hsum (S) : ∑ z, tilt p ν (a S) z = 1 := by
    simpa only [mul_one,b.ν_sum] using tilt_integral p ν (a S) b.p_nonneg
      b.ν_nonneg b.dom (fun _ => 1) (fun _ _ _ => rfl)
  refine ⟨b.p_nonneg,b.p_sum,fun z => mul_nonneg (b.p_nonneg z) (hn _ z),
    hsum _,?_,?_,b.symm.exchangeable,hn,fun U _ => hsum _,?_,?_⟩
  · intro z hz
    exact (b.p_nonneg z).lt_of_ne fun he => hz.ne' (by simp [tilt,← he])
  · rw [tilt_cost p ν _ b.p_nonneg b.ν_nonneg b.dom]
    simpa [native] using b.cost (native D univ)
  · intro U hu
    unfold scores
    rw [ratio_cost p ν _ b.p_nonneg b.ν_nonneg b.dom]
    simpa [native,hu] using b.cost (native D U)
  intro U _ f
  have hg := reads_augmented p ν a b.restrict U f
  have he := fibre_projection p ν _ _ b.p_nonneg b.ν_nonneg b.dom _ (b.probes U _ hg)
  simpa only [tilt,scores,mul_assoc] using he

/-- Fix the block size, quadratic budget and error tolerance. The same
finite observation design works for every pair of finite laws satisfying
the raw symmetry, independence and relative entropy assumptions. -/
theorem approximate_native (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n D : ℕ) (L : Finset ℝ) (r : ℝ → ℝ),
      t ≤ n ∧ 0 < D ∧ (∀ x, 0 ≤ x → r x ∈ L) ∧
      ∀ (Ω Y : Type) [Fintype Ω] [Fintype Y] (p ν : Ω → ℝ)
        (a : Finset (Role n D) → Ω → Y), Native C p ν a →
        ∀ B : Finset (Fin n), B.card = t →
          ∃ f : Ω → ℝ, Reads (view (rounded r (scores p ν a)) B D) f ∧
            (∑ z, p z * |scores p ν a (native D B) z - f z|) ≤ ε := by
  obtain ⟨n,D,L,r,hn,hD,hr,h⟩ := approximate t ht C (C * (t : ℝ)^2) ε hC (by positivity) hε
  refine ⟨n,D,L,r,hn,hD,hr,?_⟩
  intro Ω Y _ _ p ν a b
  exact h Ω p _ _ (b.experiment t)

end UniversalClique.FiniteScore
