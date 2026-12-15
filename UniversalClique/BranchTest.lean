module

public import UniversalClique.TrialMean
public import UniversalClique.MeanTest

/-!
# One history and a binary test on the observed pair

The tested sites are drawn without replacement. The test may see a
pair-only record. Additional labels will be sampled at the two endpoints
after drawing this record, and will be invisible to the decoder.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open Merge RelativeEntropy

structure BranchTest (J H I X V L Z : Type) [Fintype J] [Fintype H] [Fintype X] [Fintype Z] where
  w : J → ℝ
  hist : J → H → ℝ
  site : J → I → H → X → ℝ
  pair : J → H → I → I → Z → ℝ
  left : J → I → I → Z → X
  right : J → I → I → Z → X
  vertex : J → I → X → V
  arm : J → I → I → X → L
  fail : J → I → I → Z → Bool
  w_nn : ∀ j, 0 ≤ w j
  w_sum : ∑ j, w j = 1
  hist_nn : ∀ j a, 0 ≤ hist j a
  hist_sum : ∀ j, ∑ a, hist j a = 1
  site_sum : ∀ j i a, ∑ x, site j i a x = 1
  coupling : ∀ j a i k, i ≠ k → PairLaw.Coupling (site j i a) (site j k a)
    (vertex j i) (vertex j k) (arm j i k) (arm j k i)
    (pair j a i k) (left j i k) (right j i k)

/-- A site's private labels are drawn conditionally on its observation
under the reference. Under the branch we allow arbitrary joint laws. -/
structure LocalData (J H I X Z D : Type) where
  labels : J → I → H → X → D → ℝ
  q : J → I → H → X × D → ℝ
  joint : TestIndex J H I → Z × D × D → ℝ

namespace BranchTest

variable {J H I X V L Z D : Type} [Fintype J] [Fintype H] [Fintype X] [Fintype Z]
  (b : BranchTest J H I X V L Z) (s : LocalData J H I X Z D)

def raw : Raw J H I X (X × D) where
  q := s.q
  p j i a y := b.site j i a y.1 * s.labels j i a y.1 y.2
  obs _ _ _ := Prod.fst

variable [Fintype D] [Fintype I] [DecidableEq I]

def tilt (K : ℝ) (j : J) (i : I) (a : H) : X → ℝ :=
  Pool.mean ((b.raw s).p j i a)
    (fun y => min K (s.q j i a y / (b.raw s).p j i a y)) Prod.fst

def error (K : ℝ) : ℝ :=
  ∑ j, b.w j * ∑ a, b.hist j a *
    ((∑ i, ∑ k, if i = k then 0 else
      ∑ z, b.pair j a i k z * (if b.fail j i k z then
        b.tilt s K j i a (b.left j i k z) * b.tilt s K j k a (b.right j i k z)
        else 0)) / ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ)))

def observed (j : J) (i : I) (x : X) : ℝ :=
  ∑ a, b.hist j a * marginal (s.q j i a) Prod.fst x

def cost : ℝ :=
  ∑ j, b.w j * ∑ i, ∑ a, b.hist j a * kl (s.q j i a) ((b.raw s).p j i a)

end BranchTest
end UniversalClique.Disjoint
