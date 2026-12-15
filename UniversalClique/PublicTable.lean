module

public import UniversalClique.Transfer
public import UniversalClique.PublicKL

/-!
# Selecting a common public value for the two branches

The public law has strictly positive mass on each retained value.
Conditionally on that value we specify a common reference law, two
branch laws, a kernel model and one decoder. The error and discrepancy
requirements concern averages over the same public law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open ArrayModel MergeUpper RelativeEntropy FiniteScore

structure PublicTable (m : ℕ) (W V A L : Type) [Fintype W] [Fintype V] [Fintype A]
    [Fintype L] where
  r : W → ℝ
  p : W → Outcome m V A L → ℝ
  q : Bool → W → Outcome m V A L → ℝ
  b : W → Kernels m V A L
  d : W → ArrayModel.Decoder m V A L
  hr : ∀ w, 0 < r w
  hr1 : ∑ w, r w = 1
  hp : ∀ w z, 0 ≤ p w z
  hp1 : ∀ w, ∑ z, p w z = 1
  hq : ∀ s w z, 0 ≤ q s w z
  hq1 : ∀ s w, ∑ z, q s w z = 1

namespace PublicTable

variable {m : ℕ} {W V A L : Type} [Fintype W] [Fintype V] [Fintype A] [Fintype L]
    (a : PublicTable m W V A L)

def jointRef (z : W × Outcome m V A L) := a.r z.1 * a.p z.1 z.2

def joint (s : Bool) (z : W × Outcome m V A L) := a.r z.1 * a.q s z.1 z.2

structure Fits (ε η : ℝ) : Prop where
  privacy : ∀ w, (tests (a.d w)).privacy (fun s => a.q s w) ≤ 1/8
  error : (∑ w, a.r w * ((tests (a.d w)).error (a.q false w) false +
    (tests (a.d w)).error (a.q true w) true)) ≤ ε/4
  distance : (∑ w, a.r w * tv (a.p w) (a.b w).law) ≤ η/4

end PublicTable
end UniversalClique
