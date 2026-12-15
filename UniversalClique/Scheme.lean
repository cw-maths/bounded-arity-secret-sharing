module

public import BoundedArity.DiscreteJointLaw
public import BoundedArity.Interpolation

/-!
# The probability model and the two objectives

All observations are from a single probability mass function. The sample
space can be any countable type, including the tuple of secret and shares
itself. Shares may have different countable alphabets. No entropy finiteness
assumption is imposed on the physical scheme.
-/

@[expose] public section

namespace UniversalClique

open scoped ENNReal
open BoundedArity

/-- For a fair Boolean secret, each observable event has the same joint
mass with secret false as with secret true. Tests may be arbitrary. -/
def Private {Ω V : Type} (μ : PMF Ω) (secret : Ω → Bool) (view : Ω → V) : Prop :=
  ∀ test : V → Bool,
    μ.map (fun w => (secret w, test (view w))) (false, true) =
    μ.map (fun w => (secret w, test (view w))) (true, true)

/-- A deterministic decoder must be correct at each positive-probability outcome. -/
def Recovers {Ω V : Type} (μ : PMF Ω) (secret : Ω → Bool) (view : Ω → V) : Prop :=
  ∃ decode : V → Bool, ∀ w ∈ μ.support, decode (view w) = secret w

theorem Private.postprocess {Ω V W : Type} {μ : PMF Ω} {secret : Ω → Bool}
    {view : Ω → V} (h : Private μ secret view) (f : V → W) :
    Private μ secret (f ∘ view) := fun test => h (test ∘ f)

theorem Recovers.preprocess {Ω V W : Type} {μ : PMF Ω} {secret : Ω → Bool}
    {view : Ω → V} (h : Recovers μ secret view) (f : W → V)
    {larger : Ω → W} (heq : ∀ w, f (larger w) = view w) :
    Recovers μ secret larger := by
  obtain ⟨decode, hd⟩ := h
  exact ⟨decode ∘ f, fun w hw => by simp only [Function.comp_apply, heq, hd w hw]⟩

/-- An actual deal of a fair bit, before testing any access conditions. -/
structure Deal (P : Type) where
  Ω : Type
  countableΩ : Countable Ω
  μ : PMF Ω
  secret : Ω → Bool
  fair : ∀ b : Bool, μ.map secret b = 1 / 2
  Alphabet : P → Type
  countableAlphabet : ∀ i, Countable (Alphabet i)
  share : ∀ i, Ω → Alphabet i

namespace Deal

variable {P : Type} (d : Deal P)

/-- The exact tuple seen by a coalition. -/
def view (A : Finset P) (w : d.Ω) : ∀ i : A, d.Alphabet i.val :=
  fun i => d.share i.val w

/-- Both directions of the access requirement. -/
def Perfect (auth : Finset P → Prop) : Prop :=
  (∀ A, auth A → Recovers d.μ d.secret (d.view A)) ∧
  (∀ A, ¬ auth A → Private d.μ d.secret (d.view A))

/-- Entropy in bits. Infinite entropy remains infinity. -/
noncomputable def cost (i : P) : ℝ≥0∞ :=
  pmfEntropy (d.μ.map (d.share i))

noncomputable def total [Fintype P] : ℝ≥0∞ := ∑ i, d.cost i

/-- An average larger than c times the participant count forces at
least one physical participant above that same threshold. -/
theorem large_share [Fintype P] (c : ℕ)
    (h : ↑(c * Fintype.card P ^ 2) < d.total) :
    ∃ i, ↑(c * Fintype.card P) < d.cost i := by
  by_contra! hn
  apply (not_le_of_gt h)
  calc
    d.total ≤ ∑ _i : P, (↑(c * Fintype.card P) : ℝ≥0∞) :=
      Finset.sum_le_sum (fun i _ => hn i)
    _ = ↑(c * Fintype.card P ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      ring

end Deal

end UniversalClique
