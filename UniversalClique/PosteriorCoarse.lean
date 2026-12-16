module

public import UniversalClique.KernelForget
public import UniversalClique.KernelRefinement
public import UniversalClique.SplitLaw

/-!
# Coarsening a finite comparison for the public decoder probes

Given a public observation, compare the joint law of the decoder probes
and native records with the law that samples them separately given the
observation. Forgetting extra public data costs the change in prediction
of the decoder probes. The size of the native record does not enter.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω G X H C : Type} [Fintype Ω] [Fintype G] [Fintype X] [Fintype H]

def posteriorGap (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) : ℝ :=
  tv (marginal p (fun z => (g z,x z,h z)))
    (fun w => marginal (fun z => p z * kernel p g h z w.1) (fun z => (x z,h z)) w.2)

omit [Fintype G] [Fintype H] in
theorem pred_atom_ratio (p : Ω → ℝ) (g : Ω → G) (h : Ω → H) (a : G) (z : Ω) :
    pred p (atom g a) h z =
      marginal p (fun y => (g y,h y)) (a,h z) / marginal p h (h z) := by
  rw [pred,Pool.mean]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases hh : h y = h z <;> by_cases hg : g y = a <;> simp [hh,hg,atom]

/-- Formula on a fibre. Division by zero gives zero on a null fibre. -/
theorem posteriorGap_eq (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) :
    posteriorGap p g x h =
      tv (marginal p (fun z => (g z,x z,h z)))
        (fun w => marginal p (fun z => (g z,h z)) (w.1,w.2.2) *
          marginal p (fun z => (x z,h z)) w.2 / marginal p h w.2.2) := by
  rw [posteriorGap]
  congr 1
  funext w
  rw [marginal]
  conv_rhs => arg 1; arg 2; rw [marginal]
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : (x z,h z) = w.2
  · rw [ite_eq_left hz,ite_eq_left hz,kernel,pred_atom_ratio,← hz]
    ring
  simp [hz]

theorem posteriorGap_split (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) :
    let q := marginal p (fun z => (g z,x z,h z))
    posteriorGap p g x h = tv q (splitLaw q) := by
  intro q
  let y := fun z => (g z,x z,h z)
  have proj {Y : Type} (f : G × X × H → Y) :
      marginal q f = marginal p (f ∘ y) :=
    funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p y f)
  rw [posteriorGap_eq]
  change _ = tv q (fun t => marginal q (fun z => (z.1,z.2.2)) (t.1,t.2.2) *
    marginal q Prod.snd t.2 / marginal q (fun z => z.2.2) t.2.2)
  simp only [proj]
  rfl

/-- Equivalently resample the native output and keep the public probes. -/
theorem posteriorGap_comm (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) :
    posteriorGap p g x h = posteriorGap p x g h := by
  rw [posteriorGap_eq,posteriorGap_eq,tv,tv]
  simp only [Fintype.sum_prod_type]
  conv_rhs => arg 1; rw [sum_comm]
  refine congrArg (· / 2) (sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun t _ => ?_)
  have he : marginal p (fun z => (g z,x z,h z)) (a,b,t) =
      marginal p (fun z => (x z,g z,h z)) (b,a,t) := by
    refine sum_congr rfl fun z _ => ?_
    simp only [Prod.mk.injEq,and_left_comm]
  rw [he,mul_comm]

variable [Fintype C]

/-- The loss for going from c to h is independent of the number of
native outcomes, even when the native data depend on the chosen depth. -/
theorem posterior_coarse (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) (c : Ω → C)
    (ε δ : ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hc : Reads c h)
    (hen : ∀ a, Real.sqrt (energy p (atom g a) c - energy p (atom g a) h) ≤ δ)
    (ht : posteriorGap p g x c ≤ ε) :
    posteriorGap p g x h ≤ ε + (Fintype.card G : ℝ) * δ / 2 := by
  refine coarsen_tv p g h c c (fun z => (x z,h z)) δ ε hp hp1 hc
    (fun _ _ he => he) hen ?_
  exact forget_tv p g c (fun z => (x z,c z)) (fun z => (x z,h z))
    (fun _ _ he => Prod.ext (Prod.mk.inj he).1 (hc _ _ (Prod.mk.inj he).2)) ε ht

end UniversalClique.FiniteScore
