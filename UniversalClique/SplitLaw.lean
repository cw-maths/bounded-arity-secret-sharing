module

public import UniversalClique.KeyWeights

/-!
# The conditionally independent law of a triple

Keep the two marginals on (X,Z) and (Y,Z) while making the first two
coordinates independent given the last. A null value of Z contributes
zero mass.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy

def splitLaw {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (q : X × Y × Z → ℝ) (a : X × Y × Z) : ℝ :=
  marginal q (fun z => (z.1, z.2.2)) (a.1, a.2.2) * marginal q Prod.snd a.2 /
    marginal q (fun z => z.2.2) a.2.2

end UniversalClique.FiniteScore
