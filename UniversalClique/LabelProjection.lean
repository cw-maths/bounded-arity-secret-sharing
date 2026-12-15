module

public import UniversalClique.Pool
public import UniversalClique.Clipping
public import UniversalClique.Projection

/-!
# Forgetting the labels to a history in the error estimate

Equation (4) still applies when the clipped likelihood of each full
increment is replaced by its conditional mean on the observed site.
The failure test can involve the pair-only label. The screening assumption
is on the reference law and includes that failure event.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

variable {Ω W W' V V' A A' X Y : Type*} [Fintype Ω] [Fintype W] [Fintype W']

/-- Given the entire left increment, the conditional expectation of the
opposite test times the indicator of B depends only on the observed site.
This is the equality of integrals against all tests of the left increment. -/
def Screens (p : Ω → ℝ) (B : Finset Ω) (l : Ω → W) (r : Ω → W') (u : W → X) : Prop :=
  ∀ g : W' → ℝ, ∃ m : X → ℝ, ∀ f : W → ℝ,
    (∑ z ∈ B, p z * (f (l z) * g (r z))) =
      ∑ d, marginal p l d * (f d * m (u d))

variable {q p : Ω → ℝ} {B : Finset Ω} {l : Ω → W} {r : Ω → W'}
    {u : W → X} {v : W' → Y}

omit [Fintype W'] in
/-- Project one factor using its own unconditioned marginal under the
reference, even though the pair test is restricted to the error event. -/
theorem Screens.replace [Fintype X] (h : Screens p B l r u)
    (hp : ∀ z, 0 ≤ p z) (f : W → ℝ) (g : W' → ℝ) :
    (∑ z ∈ B, p z * (f (l z) * g (r z))) =
      ∑ z ∈ B, p z * (Pool.mean (marginal p l) f u (u (l z)) * g (r z)) := by
  obtain ⟨m, hm⟩ := h g
  exact (hm f).trans ((Pool.isMean (marginal_nonneg hp l) f u m).trans
    (hm (fun d => Pool.mean (marginal p l) f u (u d))).symm)

/-- The product integral on the event is invariant after projecting both
factors. No independence of the two observed sites is required. -/
theorem project_event [Fintype X] [Fintype Y] (hl : Screens p B l r u)
    (hr : Screens p B r l v) (hp : ∀ z, 0 ≤ p z) (f : W → ℝ) (g : W' → ℝ) :
    (∑ z ∈ B, p z * (f (l z) * g (r z))) =
      ∑ z ∈ B, p z * (Pool.mean (marginal p l) f u (u (l z)) *
        Pool.mean (marginal p r) g v (v (r z))) := by
  refine (hl.replace hp f g).trans ?_
  simpa only [mul_comm] using hr.replace hp g (fun d => Pool.mean (marginal p l) f u (u d))

/-- This observed tilt is determined entirely by the endpoint marginals
of the two laws, the observation map, and the cutoff. -/
def Endpoint.projected (i : Endpoint Ω W V A) (q p : Ω → ℝ) (u : W → X) (K : ℝ) : X → ℝ :=
  Pool.mean (marginal p i.observe)
    (fun d => min K (marginal q i.observe d / marginal p i.observe d)) u

variable {i : Endpoint Ω W V A} {j : Endpoint Ω W' V' A'}

/-- Equation (4) after removing the labels to the history. -/
theorem clipping_bound_projected [Fintype V] [Fintype V'] [Fintype A] [Fintype A']
    [Fintype X] [Fintype Y]
    (hq : ∀ z, 0 ≤ q z) (hp : ∀ z, 0 ≤ p z) (hdom : ∀ z, 0 < q z → 0 < p z)
    (hq1 : ∑ z, q z = 1) (hind : IndependentVertices i j p)
    (hfill : SeparateFillings i j p) (B : Finset Ω)
    (hl : Screens p B i.observe j.observe u) (hr : Screens p B j.observe i.observe v)
    {K : ℝ} (hK : 0 ≤ K) :
    ∑ z ∈ B, p z * (i.projected q p u K (u (i.observe z)) *
      j.projected q p v K (v (j.observe z))) ≤
      ∑ z ∈ B, q z + Real.sqrt (kl q (comparison i j q p) / 2) +
        K * (Real.sqrt (2*i.armCost q p) + Real.sqrt (2*j.armCost q p)) := by
  exact (project_event hl hr hp
    (fun d => min K (marginal q i.observe d / marginal p i.observe d))
    (fun d => min K (marginal q j.observe d / marginal p j.observe d))).symm.trans_le
      (clipping_bound hq hp hdom hq1 hind hfill B hK)

end UniversalClique.RelativeEntropy

namespace UniversalClique.Merge.Raw

open RelativeEntropy

/-- Endpoint marginal compatibility identifies the test above with the
tilt in the merged experiment, uniformly in the choice of partner. -/
theorem branch_tilt_eq {J A I X D Ω V L : Type} [Fintype D] [Fintype Ω]
    (r : Raw J A I X D) (hist : J → A → ℝ) (update : J → I → A → X → ℝ)
    (j : J) (i : I) (a : A) (e : Endpoint Ω D V L) (q p : Ω → ℝ)
    (hq : marginal q e.observe = r.q j i a) (hp : marginal p e.observe = r.p j i a)
    (K : ℝ) :
    (r.branch K hist update).tilt j i a = e.projected q p (r.obs j i a) K := by
  unfold Endpoint.projected
  rw [hq, hp]
  rfl

end UniversalClique.Merge.Raw
