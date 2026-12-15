module

public import UniversalClique.ArmEnergy

/-!
# The contribution of one shared edge

For distinct tested sites, a pair law can correlate the two arms arbitrarily.
Only the vertex and the arm on the tested edge are needed to summarize each
site for the other. The remaining fillings can be different at every site.
The identities below are integral identities so they also apply to laws with
zero-mass atoms.
-/

@[expose] public section

namespace UniversalClique.PairLaw

open ArmEnergy

variable {X Y Ω V W A B : Type*} [Fintype X] [Fintype Y] [Fintype Ω]

/-- Hypotheses on a finite merged law at two sites. The maps `l` and `u`
read the sites from the joint outcome. The two `fill` conditions say that the
conditional mean of a test of the opposite site depends only on this site's
vertex and shared arm. The two `indep` conditions express independence of a
vertex from the other vertex and its arm, as given by independent vertex
draws with a no-signalling edge kernel. -/
structure Coupling (p : X → ℝ) (p' : Y → ℝ) (v : X → V) (w : Y → W)
    (a : X → A) (b : Y → B) (r : Ω → ℝ) (l : Ω → X) (u : Ω → Y) : Prop where
  nonneg : ∀ z, 0 ≤ r z
  left : ∀ f : X → ℝ, (∑ z, r z * f (l z)) = ∑ x, p x * f x
  right : ∀ g : Y → ℝ, (∑ z, r z * g (u z)) = ∑ y, p' y * g y
  fillLeft : ∀ g : Y → ℝ, ∃ m : V × A → ℝ, ∀ f : X → ℝ,
    (∑ z, r z * (f (l z) * g (u z))) = ∑ x, p x * (f x * m (v x, a x))
  fillRight : ∀ f : X → ℝ, ∃ m : W × B → ℝ, ∀ g : Y → ℝ,
    (∑ z, r z * (f (l z) * g (u z))) = ∑ y, p' y * (g y * m (w y, b y))
  indepLeft : ∀ (f : V → ℝ) (g : W × B → ℝ),
    (∑ z, r z * (f (v (l z)) * g (w (u z), b (u z)))) =
      (∑ x, p x * f (v x)) * ∑ y, p' y * g (w y, b y)
  indepRight : ∀ (f : V × A → ℝ) (g : W → ℝ),
    (∑ z, r z * (f (v (l z), a (l z)) * g (w (u z)))) =
      (∑ x, p x * f (v x, a x)) * ∑ y, p' y * g (w y)

variable {p : X → ℝ} {p' : Y → ℝ} {v : X → V} {w : Y → W}
    {a : X → A} {b : Y → B} {r : Ω → ℝ} {l : Ω → X} {u : Ω → Y}
    {F : X → ℝ} {G : Y → ℝ} {μ : V → ℝ} {ν : W → ℝ}
    {q : V × A → ℝ} {t : W × B → ℝ}

/-- For the product test, project both factors onto their own vertex and
arm. The two conditional mean identities are with respect to the separate
one-site laws. -/
theorem project (h : Coupling p p' v w a b r l u)
    (hq : IsMean p F (fun x => (v x, a x)) q)
    (ht : IsMean p' G (fun y => (w y, b y)) t) :
    (∑ z, r z * (F (l z) * G (u z))) =
      ∑ z, r z * (q (v (l z), a (l z)) * t (w (u z), b (u z))) := by
  obtain ⟨m, hm⟩ := h.fillLeft G
  obtain ⟨n, hn⟩ := h.fillRight (fun x => q (v x, a x))
  exact (hm F).trans ((hq m).trans ((hm (fun x => q (v x, a x))).symm.trans
    ((hn G).trans ((ht n).trans (hn (fun y => t (w y, b y))).symm))))

omit [Fintype Y] [Fintype Ω] in
private theorem preserve {D : Type*} {d : X → D} {m : D → ℝ} (h : IsMean p F d m) :
    (∑ x, p x * m (d x)) = ∑ x, p x * F x := by
  simpa only [mul_one] using (h (fun _ => 1)).symm

/-- The covariance between site tests is exactly the joint mean of the
product of the two centered one-arm projections. -/
theorem centered_identity (h : Coupling p p' v w a b r l u)
    (hv : IsMean p F v μ) (hw : IsMean p' G w ν)
    (hq : IsMean p F (fun x => (v x, a x)) q)
    (ht : IsMean p' G (fun y => (w y, b y)) t) :
    (∑ z, r z * (F (l z) * G (u z))) - (∑ x, p x * F x) * (∑ y, p' y * G y) =
      ∑ z, r z * ((q (v (l z), a (l z)) - μ (v (l z))) *
        (t (w (u z), b (u z)) - ν (w (u z)))) := by
  have h₁ := h.indepLeft μ t
  have h₂ := h.indepRight q ν
  have h₃ := h.indepLeft μ (fun y => ν y.1)
  simp only [preserve hv, preserve hw, preserve hq, preserve ht] at h₁ h₂ h₃
  rw [project h hq ht]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h₁, h₂, h₃]
  ring

/-- Off-diagonal input for `ArmEnergy.distinct_pair_sum`. -/
theorem pair_bound (h : Coupling p p' v w a b r l u)
    (hv : IsMean p F v μ) (hw : IsMean p' G w ν)
    (hq : IsMean p F (fun x => (v x, a x)) q)
    (ht : IsMean p' G (fun y => (w y, b y)) t) :
    2 * ((∑ x, p x * F x) * (∑ y, p' y * G y) - ∑ z, r z * (F (l z) * G (u z))) ≤
      (∑ x, p x * (q (v x, a x) - μ (v x)) ^ 2) +
      ∑ y, p' y * (t (w y, b y) - ν (w y)) ^ 2 := by
  have hc := pair_correction r
    (fun z => q (v (l z), a (l z)) - μ (v (l z)))
    (fun z => t (w (u z), b (u z)) - ν (w (u z))) h.nonneg
  rw [← centered_identity h hv hw hq ht,
    h.left (fun x => (q (v x, a x) - μ (v x)) ^ 2),
    h.right (fun y => (t (w y, b y) - ν (w y)) ^ 2)] at hc
  linarith only [hc]

end UniversalClique.PairLaw
