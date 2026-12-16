module

public import UniversalClique.PosteriorCoarse
public import UniversalClique.RevealMark

/-!
# Keeping public decoder probes in a native approximation

The approximating kernel is left unchanged when the probe value is
announced. We pay for conditional dependence once and keep the exact
new public marginal. No lower bound on the mass of a public atom is needed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper ArmRepair Finset
open scoped Classical

variable {Ω G X H Y : Type} [Fintype Ω] [Fintype G] [Fintype X] [Fintype H] [Fintype Y]

theorem posterior_forget (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H) (y : Ω → Y)
    (hr : Reads (fun z => (x z,h z)) y) : posteriorGap p g y h ≤ posteriorGap p g x h :=
  forget_tv p g h (fun z => (x z,h z)) (fun z => (y z,h z))
    (fun _ _ he => Prod.ext (hr _ _ he) (Prod.mk.inj he).2) _ le_rfl

omit [Fintype X] [Fintype H] in
private theorem fibre_native (p : Ω → ℝ) (x : Ω → X) (h : Ω → H)
    (t : H) (a : X) (he : marginal p h t ≠ 0) :
    marginal (update p h t) x a =
      marginal p (fun z => (x z,h z)) (a,t) / marginal p h t := by
  rw [marginal,marginal,sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : x z = a <;> by_cases ht : h z = t <;> simp [hx,ht,update,he]

theorem posterior_lift (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H)
    (k : H → X → ℝ) (hp : ∀ z, 0 ≤ p z) :
    err p x (fun z => (g z,h z)) (fun t => k t.2) ≤
      posteriorGap p g x h + err p x h k := by
  let u := fun z => (g z,h z)
  let b := fun t => marginal (update p h t) x
  have ht : posteriorGap p g x h = err p x u (fun t => b t.2) := by
    rw [posteriorGap_comm,posteriorGap_eq,err]
    congr 1
    funext w
    rw [ArmRepair.attach]
    by_cases he : marginal p h w.2.2 = 0
    · have hz : marginal p u w.2 = 0 := by
        have heq : marginal (marginal p u) Prod.snd w.2.2 = marginal p h w.2.2 :=
          @marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p u Prod.snd _
        exact ((marginal_nonneg hp u _).eq_or_lt.resolve_right
          (fun hpos => (marginal_pos (marginal_nonneg hp u) hpos Prod.snd).ne'
            (heq.trans he))).symm
      rw [hz,zero_mul,he,div_zero]
    unfold b
    rw [fibre_native p x h w.2.2 w.1 he,← mul_div_assoc, mul_comm]
  rw [ht]
  refine (ArmRepair.triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [attach_tv _ (marginal_nonneg hp u),err_average _ _ _ _ hp,marginal_sum,marginal_sum]

end UniversalClique.FiniteScore
