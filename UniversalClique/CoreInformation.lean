module

public import UniversalClique.Setup
public import UniversalClique.ConditionalTable

/-!
# Information prices after compressing observations

A compressed observation is a deterministic function of the original.
At every point of a fixed core, it preserves the entire original fibre.
Such compressions preserve exact privacy. When each entropy falls by at
most ε, a conditional mutual information can increase by at most 2ε.
-/

@[expose] public section

namespace UniversalClique.Compression

open BoundedArity
open scoped ENNReal

/-- The original and compressed observations have the same fibres at
the core points. Outside these fibres the compression may merge values. -/
def Matches {Ω X Y : Type} (F : Finset Ω) (f : Ω → X) (g : Ω → Y) : Prop :=
  (∀ v w, f v = f w → g v = g w) ∧ ∀ w ∈ F, ∀ v, g v = g w → f v = f w

namespace Matches

variable {Ω X Y X' Y' : Type} {F : Finset Ω}
  {f : Ω → X} {g : Ω → Y} {f' : Ω → X'} {g' : Ω → Y'}

theorem pair (hf : Matches F f g) (hf' : Matches F f' g') :
    Matches F (fun w => (f w,f' w)) (fun w => (g w,g' w)) := by
  constructor
  · intro v w h
    exact Prod.ext (hf.1 v w (congrArg Prod.fst h)) (hf'.1 v w (congrArg Prod.snd h))
  · intro w hw v h
    exact Prod.ext (hf.2 w hw v (congrArg Prod.fst h)) (hf'.2 w hw v (congrArg Prod.snd h))

theorem «private» {μ : PMF Ω} {s : Ω → Bool} (hf : Matches F f g) (h : Private μ s f) :
    Private μ s g := h.of_factors (fun v w => hf.1 v w)

end Matches

/-- In the four-entropy formula the two positive terms can only
decrease. The two subtracted terms each contribute at most ε. -/
theorem cmi_le {Ω X Y Z X' Y' Z' : Type} (μ : PMF Ω) (hμ : pmfEntropy μ ≠ ⊤)
    (F : Finset Ω) (ε : ℝ)
    (hcore : ∀ (A B : Type) (f : Ω → A) (g : Ω → B),
      Matches F f g → pmfEntropyReal (μ.map f) ≤ pmfEntropyReal (μ.map g) + ε)
    {x : Ω → X} {y : Ω → Y} {z : Ω → Z} {x' : Ω → X'} {y' : Ω → Y'} {z' : Ω → Z'}
    (hx : Matches F x x') (hy : Matches F y y') (hz : Matches F z z') :
    cmi μ x' y' z' ≤ cmi μ x y z + 2 * ε := by
  have hxz := entropy_of_factor μ hμ (x := fun w => (x' w,z' w)) (y := fun w => (x w,z w))
    (fun v w => (hx.pair hz).1 v w)
  have hyz := entropy_of_factor μ hμ (x := fun w => (y' w,z' w)) (y := fun w => (y w,z w))
    (fun v w => (hy.pair hz).1 v w)
  have h₁ := hcore _ _ _ _ hz
  have h₂ := hcore _ _ _ _ (hx.pair (hy.pair hz))
  unfold cmi
  linarith only [hxz,hyz,h₁,h₂]

end UniversalClique.Compression
