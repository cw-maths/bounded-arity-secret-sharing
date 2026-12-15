module

public import UniversalClique.Scheme
public import UniversalClique.Budget

/-!
# Common setup, conditional information costs and random prefixes

A setup has one underlying draw and one observation for each possible message.
The privacy and reconstruction tests only use a single message. The model
requires finite entropy of the setup's underlying draw to justify the real
entropy differences below. This condition is *only* on the intermediate
experiment, never on the physical lower bound.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

/-- I(X ; Y | Z) in bits via the four marginal entropies.
We only use this expression when the underlying entropy is finite. -/
noncomputable def cmi {Ω X Y Z : Type} (μ : PMF Ω)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : ℝ :=
  pmfEntropyReal (μ.map (fun w => (x w, z w))) +
    pmfEntropyReal (μ.map (fun w => (y w, z w))) -
    pmfEntropyReal (μ.map z) - pmfEntropyReal (μ.map (fun w => (x w, y w, z w)))

/-- One law for all targets, allowing correlated keys and arbitrary messages. -/
structure Setup (k : ℕ) extends Deal (Fin k) where
  entropyFinite : pmfEntropy μ ≠ ⊤
  Public : Type
  countablePublic : Countable Public
  z : Ω → Public
  Message : Finset (Fin k) → Type
  countableMessage : ∀ T, Countable (Message T)
  msg : ∀ T, Ω → Message T

namespace Setup

variable {k : ℕ} (u : Setup k)

def givenKeys (A : Finset (Fin k)) (w : u.Ω) :=
  (u.z w, u.toDeal.view A w)

/-- Any target pair recovers. All outsiders plus one target remain private. -/
def Implements : Prop :=
  Private u.μ u.secret (u.givenKeys univ) ∧
    ∀ T : Finset (Fin k), 2 ≤ T.card →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        Recovers u.μ u.secret (fun w => (u.z w, u.msg T w, u.share i w, u.share j w))) ∧
      (∀ i ∈ T,
        Private u.μ u.secret (fun w => (u.givenKeys (insert i Tᶜ) w, u.msg T w)))

/-- All four entropies used by any price below are finite. -/
theorem finite_observation {V : Type} (f : u.Ω → V) :
    pmfEntropy (u.μ.map f) ≠ ⊤ :=
  pmfEntropy_map_ne_top u.μ f u.entropyFinite

noncomputable def dependence (i j : Fin k) (A : Finset (Fin k)) : ℝ :=
  cmi u.μ (u.share i) (u.share j) (u.givenKeys A)

noncomputable def messageCost (T : Finset (Fin k)) (i : Fin k) (A : Finset (Fin k)) : ℝ :=
  cmi u.μ (u.share i) (u.msg T) (u.givenKeys A)

/-- Exactly the two price tests, with the conditioning set disjoint from
the displayed keys. The setup itself may depend on k. -/
def Within (C : ℝ) : Prop :=
  (∀ i j, i ≠ j → ∀ A : Finset (Fin k), i ∉ A → j ∉ A → u.dependence i j A ≤ C) ∧
    (∀ T : Finset (Fin k), 2 ≤ T.card → ∀ i, ∀ A : Finset (Fin k), i ∉ A →
      u.messageCost T i A ≤ C)

/-- The two scalar profiles sought from the physical construction.
The bounds for individual prices here are the random-prefix formulas,
before proving a uniform bound in all conditioning contexts. -/
structure Profiles (C : ℝ) where
  d : ℕ → ℝ
  h : ℕ → ℝ
  d_nonneg : ∀ r < 4 * k, 0 ≤ d r
  d_sum : (∑ r ∈ range (4 * k), d r) ≤ 225 * (4 * (k : ℝ)) * C
  h_decr : ∀ r < 4 * k, h (r + 1) ≤ h r
  h_sum : (∑ r ∈ range (4 * k), (h 0 - h r)) ≤ (225 / 4 : ℝ) * C * (4 * (k : ℝ)) ^ 2
  key_bound : ∀ i j, i ≠ j → ∀ A : Finset (Fin k), i ∉ A → j ∉ A →
    u.dependence i j A ≤
      (∑ r ∈ range k, (h (A.card + r) - h (A.card + r + 1))) / (k : ℝ)
  msg_bound : ∀ T : Finset (Fin k), 2 ≤ T.card → ∀ i, ∀ A : Finset (Fin k), i ∉ A →
    u.messageCost T i A ≤ (∑ r ∈ range k, d (A.card + r)) / (k : ℝ)

/-- Once the two profiles have been constructed, Lean checks the passage
to a simultaneous per-key cost independent of k. -/
theorem within_of_profiles {C : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (p : u.Profiles C) :
    u.Within (900 * C) := by
  have hcard (A : Finset (Fin k)) : A.card ≤ k := by
    simpa using A.card_le_univ
  constructor
  · intro i j hij A hi hj
    refine (p.key_bound i j hij A hi hj).trans ?_
    exact (Budget.pair_prefix_bound k A.card p.h C hk (hcard A) p.h_decr p.h_sum).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hc)
  · intro T hT i A hi
    exact (p.msg_bound T hT i A hi).trans
      (Budget.message_prefix_bound k A.card p.d C hk (hcard A) p.d_nonneg p.d_sum)

end Setup

/-- OPEN. Proposition 2 in the draft, specialized to common deals of
finite entropy. Each fixed bound must eventually fail for every setup. -/
def CliqueObstruction : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ u : Setup k, u.Implements → ¬ u.Within C

end UniversalClique
