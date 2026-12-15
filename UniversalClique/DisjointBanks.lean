module

public import UniversalClique.BankSite
public import UniversalClique.Projection

/-!
# Building the merged laws from disjoint sets of arms

Y records the vertex and the arms within the tested pool. Z is the
corresponding pair record. The U and W coordinates contain the arms
towards the two outside pools, including the untouched coordinates.
Each history changes only the bank facing its pool. Both histories can
therefore update the same tested site without conditioning the original
law on their simultaneous occurrence.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open Merge BankCoupling

/-- Data within the tested pool for a fixed choice of partition and length. -/
structure Core (J I Y V L Z : Type) [Fintype Y] [Fintype Z] where
  p : J → I → Y → ℝ
  vertex : J → I → Y → V
  arm : J → I → I → Y → L
  pair : J → I → I → Z → ℝ
  left : J → I → I → Z → Y
  right : J → I → I → Z → Y
  nn : ∀ j i x, 0 ≤ p j i x
  norm : ∀ j i, ∑ x, p j i x = 1
  arms : ∀ j i, ArmEnergy.IndependentArms (p j i) (vertex j i) (arm j i)
  coupling : ∀ j i k, i ≠ k → PairLaw.Coupling (p j i) (p j k) (vertex j i) (vertex j k)
    (arm j i k) (arm j k i) (pair j i k) (left j i k) (right j i k)

/-- The law of a history and the kernels on the arms facing it.
Support inclusion is only needed in the direction from the updated
law to the original one. -/
structure Bank (J I V A U : Type) [Fintype A] [Fintype U] where
  hist : J → A → ℝ
  prior : J → I → V → U → ℝ
  post : J → I → A → V → U → ℝ
  hist_nn : ∀ j a, 0 ≤ hist j a
  hist_sum : ∀ j, ∑ a, hist j a = 1
  prior_nn : ∀ j i v u, 0 ≤ prior j i v u
  prior_sum : ∀ j i v, ∑ u, prior j i v u = 1
  post_nn : ∀ j i a v u, 0 ≤ post j i a v u
  post_sum : ∀ j i a v, ∑ u, post j i a v u = 1
  ac : ∀ j i a v u, prior j i v u = 0 → post j i a v u = 0

variable {J I Y V L Z A B U W D E : Type}

namespace Bank

variable [Fintype A] [Fintype U] (b : Bank J I V A U)

def ratio (j : J) (i : I) (a : A) (v : V) (u : U) : ℝ :=
  b.post j i a v u / b.prior j i v u

theorem ratio_nn (j : J) (i : I) (a : A) (v : V) (u : U) : 0 ≤ b.ratio j i a v u :=
  div_nonneg (b.post_nn _ _ _ _ _) (b.prior_nn _ _ _ _)

theorem update (j : J) (i : I) (a : A) (v : V) (u : U) :
    b.prior j i v u * b.ratio j i a v u = b.post j i a v u := by
  by_cases h : b.prior j i v u = 0
  · rw [h, zero_mul, b.ac j i a v u h]
  · exact mul_div_cancel₀ _ h

end Bank

abbrev Site (Y U W : Type) := Y × U × W
abbrev Pair (Z U W : Type) := Z × (U × U) × (W × W)

variable [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U] [Fintype W]

/-- The two independent histories use the same outer random choice j. -/
structure Plan (J I Y V L Z A B U W : Type) [Fintype J] [Fintype A] [Fintype B]
    [Fintype Y] [Fintype Z] [Fintype U] [Fintype W] where
  w : J → ℝ
  prob : ∀ j, 0 ≤ w j
  norm : ∑ j, w j = 1
  core : Core J I Y V L Z
  first : Bank J I V A U
  second : Bank J I V B W

namespace Plan

variable (b : Plan J I Y V L Z A B U W)

def base (j : J) (i : I) : Site Y U W → ℝ :=
  site (b.core.p j i) (b.core.vertex j i) (b.first.prior j i) (b.second.prior j i)

def density₀ (j : J) (i : I) (a : A) (x : Site Y U W) : ℝ :=
  b.first.ratio j i a (b.core.vertex j i x.1) x.2.1

def density₁ (j : J) (i : I) (a : B) (x : Site Y U W) : ℝ :=
  b.second.ratio j i a (b.core.vertex j i x.1) x.2.2

/-- With one history retained the other bank stays at its prior. -/
def single₀ (j : J) (i : I) (a : A) : Site Y U W → ℝ :=
  site (b.core.p j i) (b.core.vertex j i) (b.first.post j i a) (b.second.prior j i)

def single₁ (j : J) (i : I) (a : B) : Site Y U W → ℝ :=
  site (b.core.p j i) (b.core.vertex j i) (b.first.prior j i) (b.second.post j i a)

theorem update₀ (j : J) (i : I) (a : A) (x : Site Y U W) :
    b.base j i x * b.density₀ j i a x = b.single₀ j i a x := by
  unfold base single₀ site density₀
  rw [mul_right_comm, mul_assoc (b.core.p _ _ _), Bank.update]

theorem update₁ (j : J) (i : I) (a : B) (x : Site Y U W) :
    b.base j i x * b.density₁ j i a x = b.single₁ j i a x := by
  unfold base single₁ site density₁
  rw [mul_assoc, Bank.update]

variable [Fintype D] [Fintype E]
variable (r : Raw J A I (Site Y U W) D) (s : Raw J B I (Site Y U W) E) (K : ℝ)

/-- Reuse the tested edge and sample fresh external arms conditional on
the two endpoint vertices. The weight at each site is computed from
its own increment law before the partner is selected. -/
def experiment : Experiment J A B I (Site Y U W) V L (Pair Z U W) where
  w := b.w
  first := r.branch K b.first.hist b.density₀
  second := s.branch K b.second.hist b.density₁
  base := b.base
  vertex j i x := b.core.vertex j i x.1
  arm j i k x := b.core.arm j i k x.1
  left h i k := BankCoupling.left (b.core.left h.1 i k)
  right h i k := BankCoupling.right (b.core.right h.1 i k)
  pair h i k := BankCoupling.pair (b.core.pair h.1 i k) (b.core.left h.1 i k)
    (b.core.right h.1 i k) (b.core.vertex h.1 i) (b.core.vertex h.1 k)
    (b.first.post h.1 i h.2.1) (b.first.post h.1 k h.2.1)
    (b.second.post h.1 i h.2.2) (b.second.post h.1 k h.2.2)

theorem merged_site (h : Context J A B) (i : I) :
    (b.experiment r s K).site h i =
      site (b.core.p h.1 i) (b.core.vertex h.1 i)
        (b.first.post h.1 i h.2.1) (b.second.post h.1 i h.2.2) := by
  funext x
  change b.base h.1 i x * b.density₀ h.1 i h.2.1 x * b.density₁ h.1 i h.2.2 x = _
  rw [update₀]
  unfold single₀ site density₁
  rw [mul_assoc, Bank.update]

end Plan

open RelativeEntropy

/-- Full increments have the specified one-history site law after
projection. The extra labels may have arbitrary conditional laws. -/
structure Increments {H X : Type} [Fintype D] (r : Raw J H I X D)
    (p : J → I → H → X → ℝ) : Prop where
  nn : ∀ j i a d, 0 ≤ r.q j i a d
  ref_nn : ∀ j i a d, 0 ≤ r.p j i a d
  dom : ∀ j i a d, 0 < r.q j i a d → 0 < r.p j i a d
  norm : ∀ j i a, ∑ d, r.q j i a d = 1
  ref_norm : ∀ j i a, ∑ d, r.p j i a d = 1
  project : ∀ j i a x, p j i a x = marginal (r.p j i a) (r.obs j i a) x

namespace Plan

variable [Fintype D] [Fintype E]
variable {b : Plan J I Y V L Z A B U W}
  {r : Raw J A I (Site Y U W) D} {s : Raw J B I (Site Y U W) E} {K : ℝ}

theorem valid₀ (hr : Increments r b.single₀) (hK : 0 ≤ K) :
    r.Valid (r.branch K b.first.hist b.density₀) b.base K :=
  Raw.branch_valid hr.nn hr.ref_nn hr.dom hr.norm hr.ref_norm
    (fun j i a x => (b.update₀ j i a x).trans (hr.project j i a x)) hK

theorem valid₁ (hs : Increments s b.single₁) (hK : 0 ≤ K) :
    s.Valid (s.branch K b.second.hist b.density₁) b.base K :=
  Raw.branch_valid hs.nn hs.ref_nn hs.dom hs.norm hs.ref_norm
    (fun j i a x => (b.update₁ j i a x).trans (hs.project j i a x)) hK

/-- No conditional independence or coupling hypotheses are needed on
the merged laws themselves. Both follow from the tested core and the
two separately normalized bank kernels. -/
theorem valid (hr : Increments r b.single₀) (hs : Increments s b.single₁) (hK : 0 ≤ K) :
    (b.experiment r s K).Valid K := by
  refine ⟨b.prob, b.norm, b.first.hist_nn, b.second.hist_nn, b.first.hist_sum,
    b.second.hist_sum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j i x => mul_nonneg (mul_nonneg (b.core.nn j i x.1)
      (b.first.prior_nn _ _ _ _)) (b.second.prior_nn _ _ _ _)
  · exact fun j i => BankCoupling.site_sum _ _ _ _ (b.core.norm j i)
      (b.first.prior_sum j i) (b.second.prior_sum j i)
  · exact fun j i a x => b.first.ratio_nn _ _ _ _ _
  · exact fun j i a x => b.second.ratio_nn _ _ _ _ _
  · exact Raw.branch_tilt_bound hr.nn hr.ref_nn hK
  · exact Raw.branch_tilt_bound hs.nn hs.ref_nn hK
  · intro h i
    rw [merged_site]
    exact BankCoupling.site_sum _ _ _ _ (b.core.norm h.1 i)
      (b.first.post_sum _ _ _) (b.second.post_sum _ _ _)
  · intro h i
    rw [merged_site]
    exact BankCoupling.arms (b.core.arms h.1 i) _ _
      (b.first.post_sum _ _ _) (b.second.post_sum _ _ _)
  · intro h i k hik
    rw [merged_site, merged_site]
    exact BankCoupling.extend (b.core.coupling h.1 i k hik) _ _ _ _
      (b.first.post_nn _ _ _) (b.first.post_nn _ _ _)
      (b.second.post_nn _ _ _) (b.second.post_nn _ _ _)
      (b.first.post_sum _ _ _) (b.first.post_sum _ _ _)
      (b.second.post_sum _ _ _) (b.second.post_sum _ _ _)

end Plan
end UniversalClique.Disjoint
