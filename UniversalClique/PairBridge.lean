module

public import UniversalClique.Pool
public import UniversalClique.Comparison

/-!
# From the reference law to a pair coupling

Use the conditional filling identity of the relative entropy argument
for the merged law. No signalling for each arm and vertex independence
give the two independence identities needed by the pair estimate.
-/

@[expose] public section

namespace UniversalClique.PairLaw

open ArmEnergy RelativeEntropy
open scoped Classical

variable {X Y Ω V W A B : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
variable {r : Ω → ℝ}
variable (i : Endpoint Ω X V A) (j : Endpoint Ω Y W B)

private theorem fillAvg_eq [Fintype V] [Fintype A] (r : Ω → ℝ) (f : X → ℝ) (z : Ω) :
    i.fillAvg r f z = Pool.mean r (f ∘ i.observe) i.va (i.va z) := by
  have h := marginal_sum r i.observe
    (fun x => if (i.vertex x, i.arm x) = i.va z then f x else 0)
  simp only [mul_ite, mul_zero] at h
  unfold Endpoint.fillAvg Pool.mean
  rw [h]
  apply congrArg (· / marginal r i.va (i.va z))
  apply Finset.sum_congr rfl
  intro x _
  simp [Endpoint.va]

private theorem fill_test [Fintype V] [Fintype A] (hr : ∀ z, 0 ≤ r z)
    (hf : SeparateFillings i j r) (g : Y → ℝ) :
    ∃ m : V × A → ℝ, ∀ f : X → ℝ,
      (∑ z, r z * (f (i.observe z) * g (j.observe z))) =
        ∑ x, marginal r i.observe x * (f x * m (i.vertex x, i.arm x)) := by
  let m := Pool.mean r (j.fillAvg r g) i.va
  refine ⟨m, fun f => ?_⟩
  rw [hf f g, marginal_sum r i.observe (fun x => f x * m (i.vertex x, i.arm x))]
  simp_rw [fillAvg_eq i]
  refine Eq.trans ?_ (Pool.isMean hr (f ∘ i.observe) i.va m).symm
  simpa only [m, mul_comm] using
    Pool.isMean hr (j.fillAvg r g) i.va (Pool.mean r (f ∘ i.observe) i.va)

/-- The conditional law of the left arm given both vertices depends only
on its own vertex. This does not constrain the joint law of the two arms. -/
def NoSignal (r : Ω → ℝ) : Prop :=
  ∀ f : V × A → ℝ, ∃ m : V → ℝ,
    IsMean r (f ∘ i.va) (fun z => ((i.va z).1, (j.va z).1)) (fun t => m t.1)

private theorem indep_arm (hi : IndependentVertices i j r) (hn : NoSignal i j r)
    (f : V × A → ℝ) (g : W → ℝ) :
    (∑ z, r z * (f (i.va z) * g (j.va z).1)) =
      (∑ x, marginal r i.observe x * f (i.vertex x, i.arm x)) *
      ∑ y, marginal r j.observe y * g (j.vertex y) := by
  obtain ⟨m, hm⟩ := hn f
  rw [marginal_sum r i.observe (fun x => f (i.vertex x, i.arm x)),
      marginal_sum r j.observe (fun y => g (j.vertex y))]
  refine (hm (fun t => g t.2)).trans ((hi m g).trans ?_)
  have hmass := hm (fun _ => 1)
  simp only [mul_one] at hmass
  exact congrArg (· * ∑ z, r z * g (j.va z).1) hmass.symm

/-- The same independent-vertex and separate-filling assumptions used in
equation (2), together with no signalling in each direction, suffice for
the covariance identity and the pair bound. -/
theorem of_separate [Fintype V] [Fintype W] [Fintype A] [Fintype B]
    (hr : ∀ z, 0 ≤ r z) (hi : IndependentVertices i j r)
    (hf : SeparateFillings i j r) (hl : NoSignal i j r) (hu : NoSignal j i r) :
    Coupling (marginal r i.observe) (marginal r j.observe) i.vertex j.vertex
      i.arm j.arm r i.observe j.observe := by
  have hf' : SeparateFillings j i r := by
    intro g f
    simpa only [mul_comm] using hf f g
  have hi' : IndependentVertices j i r := by
    intro g f
    simpa only [mul_comm] using hi f g
  refine ⟨hr, fun f => (marginal_sum r i.observe f).symm,
    fun g => (marginal_sum r j.observe g).symm,
    fill_test i j hr hf, ?_, ?_, indep_arm i j hi hl⟩
  · intro f
    obtain ⟨m, hm⟩ := fill_test j i hr hf' f
    exact ⟨m, fun g => by simpa only [mul_comm] using hm g⟩
  · intro f g
    simpa only [Endpoint.va, mul_comm] using indep_arm j i hi' hu g f

end UniversalClique.PairLaw
