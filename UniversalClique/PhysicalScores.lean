module

public import UniversalClique.PhysicalReduction
public import UniversalClique.SetupScores
public import UniversalClique.OutsideComparison

/-!
# One finite experiment from a low-cost physical deal

Choose the score design before the physical scheme. One finite record
then serves every target and outside set. It has both the likelihood
predictors for the sampled native experiment and the comparison bounds
for the activated experiments.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open FiniteScore

theorem physical_scores (c t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n D k₀ : ℕ) (L : Finset ℝ) (r : ℝ → ℝ),
      t ≤ n ∧ 0 < D ∧ Fintype.card (Role n D) ≤ k₀ ∧ (∀ x, 0 ≤ x → r x ∈ L) ∧
      ∀ k ≥ k₀, ∀ d : Deal (Participant k),
        d.Perfect (authorized (canonicalCodec k)) →
        d.total ≤ ↑(c * blockSize k ^ 2) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
        ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (v : FiniteSetup k X) (p : X → Fin k → X → ℝ),
          v.Accurate δ ∧ v.setup.Within (900 * (c : ℝ) + 2*δ) ∧
          v.Marginals p ∧ v.Predictable n D t r ε p ∧
          ∀ T B : Finset (Fin k), 2 ≤ T.card → Disjoint T B →
            v.OutsideComparison T B (900 * (c : ℝ) + 2*δ) δ := by
  obtain ⟨k₁,hd⟩ := common_setup_from_physical
  obtain ⟨n,D,L,r,hn,hD,hr,h⟩ := setup_scores t ht (900 * (c : ℝ)) ε (by positivity) hε
  refine ⟨n,D,max k₁ (Fintype.card (Role n D)),L,r,hn,hD,le_max_right _ _,hr,?_⟩
  intro k hk d hperfect hlow δ hδ hδ'
  obtain ⟨u,hi,hw⟩ := hd k ((le_max_left _ _).trans hk) c d hperfect hlow
  obtain ⟨X,inst,ne,v,p,ha,hv,hp,hpred⟩ :=
    h k ((le_max_right _ _).trans hk) u hi hw δ hδ hδ'
  exact ⟨X,inst,ne,v,p,ha,hv,hp,hpred,fun _ _ ht hb => v.outside_comparison ha hv ht hb⟩

end UniversalClique
