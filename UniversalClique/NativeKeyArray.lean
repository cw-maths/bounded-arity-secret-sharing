module

public import UniversalClique.NativeArray
public import UniversalClique.NativeKeyTable

/-!
# The native array estimate for actual keys and synthetic probes

The random injection into the keys is hidden. The public record contains
observations made at those indices. It does not disclose the indices.
The reservoir size depends on the number of targets, the finite observation
alphabet and the tolerance. It is uniform in the setup and key alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid

abbrev AssignmentKeys (P E : Type) (k : ℕ) := P ⊕ E ↪ Fin k

variable {k : ℕ} {X P E Z : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (t : ℕ) (r : ℝ → Z)

/-- First sample the ordinary and synthetic physical roles, then apply
the finite table to any ordered pair of ordinary positions. -/
def keyMarks (P E : Type) :
    Data (AssignmentKeys P E k × KeyDraw k t X) P (KeyMark E t Z) :=
  fun w => v.keyTable p t w.1 r w.2

theorem key_array (n e t : ℕ) (E Z : Type) [Fintype E] [Fintype Z] [Inhabited Z]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (P : Type) [Fintype P] [DecidableEq P],
      2 * (R+1) ≤ Fintype.card P →
      ∀ k ≥ Fintype.card P + Fintype.card E, ∀ (X : Type) [Fintype X]
        (v : FiniteSetup k X) (p : X → Fin k → X → ℝ), v.Marginals p → ∀ r : ℝ → Z,
        Sampled n e (FiniteScore.tagged (v.probed p t)) (keyMarks v p t r P E) R δ := by
  obtain ⟨N,hN,H⟩ := sampled_array n e (KeyMark E t Z) δ hδ
  refine ⟨N,hN,?_⟩
  intro R hR P _ _ hP k hk X _ v p hp r
  have hn : Nonempty (AssignmentKeys P E k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  exact H R hR P _ _ (keyMarks v p t r P E) hP
    (fun z => mul_nonneg (by positivity) (v.probed_nn p t hp _))
    (FiniteScore.tagged_sum _ (v.probed_sum p t hp))

end UniversalClique.Native
