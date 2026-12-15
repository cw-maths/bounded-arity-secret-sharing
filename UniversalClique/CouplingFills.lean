module

public import UniversalClique.PairBridge

/-!
# Using a pair coupling for the likelihood comparison

A coupling already determines the conditional filling identities on both
sides. Its vertex independence follows by ignoring the arm in either
no-signalling test. The same pair law can therefore be used in the
comparison and in the covariance calculation.
-/

@[expose] public section

namespace UniversalClique.PairLaw.Coupling

open RelativeEntropy
open scoped Classical

variable {X Y Ω V W A B : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
variable {p : X → ℝ} {p' : Y → ℝ} {v : X → V} {w : Y → W}
    {a : X → A} {b : Y → B} {r : Ω → ℝ} {l : Ω → X} {u : Ω → Y}

omit [Fintype Y] in
private theorem marginal_eq
    (h : ∀ f : X → ℝ, (∑ z, r z * f (l z)) = ∑ x, p x * f x) :
    marginal r l = p := by
  funext x
  simpa [marginal, mul_ite] using h (fun y => if y = x then 1 else 0)

/-- The first endpoint has exactly the specified site marginal. -/
theorem left_marginal (h : Coupling p p' v w a b r l u) : marginal r l = p :=
  marginal_eq h.left

/-- The second endpoint has exactly the specified site marginal. -/
theorem right_marginal (h : Coupling p p' v w a b r l u) : marginal r u = p' :=
  marginal_eq h.right

/-- Forgetting the arm gives ordinary independence of the two vertices. -/
theorem vertices (h : Coupling p p' v w a b r l u) :
    IndependentVertices ⟨l,v,a⟩ ⟨u,w,b⟩ r := by
  intro f g
  exact (h.indepLeft f (fun t => g t.1)).trans
    (congrArg₂ (· * ·) (h.left (fun x => f (v x))).symm (h.right (fun y => g (w y))).symm)

omit [Fintype Y] in
private theorem fill_on_site (i : Endpoint Ω X V A) (r : Ω → ℝ) (f : X → ℝ) (z : Ω) :
    i.fillAvg r f z =
      Pool.mean (marginal r i.observe) f (fun x => (i.vertex x, i.arm x)) (i.va z) := by
  unfold Endpoint.fillAvg Pool.mean
  refine congrArg₂ (· / ·) ?_
    (@marginal_comp Ω X (V × A) _ _ (Classical.typeDecidableEq _) r i.observe
      (fun x => (i.vertex x, i.arm x)) (i.va z)).symm
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (i.vertex x, i.arm x) = i.va z <;> simp [h]

/-- The product of the two conditional filling means integrates to
the original product test, including when the marginals have zeros. -/
theorem fillings [Fintype V] [Fintype W] [Fintype A] [Fintype B]
    (h : Coupling p p' v w a b r l u) :
    SeparateFillings ⟨l,v,a⟩ ⟨u,w,b⟩ r := by
  intro f g
  have hp : ∀ x, 0 ≤ p x := h.left_marginal ▸ marginal_nonneg h.nonneg l
  have hp' : ∀ y, 0 ≤ p' y := h.right_marginal ▸ marginal_nonneg h.nonneg u
  simp only [fill_on_site, h.left_marginal, h.right_marginal, Endpoint.va]
  exact project h (Pool.isMean hp f (fun x => (v x, a x)))
    (Pool.isMean hp' g (fun y => (w y, b y)))

end UniversalClique.PairLaw.Coupling
