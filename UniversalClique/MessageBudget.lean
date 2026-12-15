module

public import UniversalClique.Experiment
public import UniversalClique.Reduction
public import UniversalClique.Consequences

/-!
# A sufficient finite set-function inequality for the physical reduction

The input, proved in PhysicalReduction, is a choice of a distribution on helper plans satisfying
a single inequality, uniformly over monotone submodular set functions.
It suffices to bound sums along orders even when a different target is
chosen at each step. Every use of the two random prefix profiles, and
the whole second budget, is discharged in the implication below.
-/

@[expose] public section

namespace UniversalClique

open Finset BoundedArity PhysicalBudget
open scoped ENNReal

namespace HelperPlan

variable {k : ℕ} {code : Codec k}

/-- The drop in marginal entropy of key i caused by the requested helper pair.
B includes the public physical observations and already known keys. -/
noncomputable def charge (a : HelperPlan code) (H : Finset (Participant k) → ℝ)
    (s : Row k → Offset k) (j : Offset k) (T : Finset (Row k)) (i : Row k)
    (A : Finset (Row k)) : ℝ :=
  let B := bankPublic s a.stage a.lower (prior s j) ∪ A.image (site s j)
  let addPair := fun V => insert (helper false (a.left j T)) (insert (helper true (a.right j T)) V)
  (H (addPair B) - H B) - (H (addPair (insert (site s j i) B)) - H (insert (site s j i) B))

variable {I : Type} [Fintype I] (p : PMF I) (f : I → HelperPlan code)

/-- The choices of plan and position are made before the choice of target. -/
noncomputable def price (H : Finset (Participant k) → ℝ)
    (T : Finset (Row k)) (i : Row k) (A : Finset (Row k)) : ℝ :=
  ∑ l, (p l).toReal * ∑ x, (positions k x).toReal * (f l).charge H x.1 x.2 T i A

theorem messageCost_eq_price (d : Deal (Participant k)) (hf : pmfEntropy d.μ ≠ ⊤)
    (T : Finset (Row k)) (i : Row k) (A : Finset (Row k)) :
    (experiment d hf p f).messageCost T i A = price p f d.H T i A := by
  simp only [experiment, randomPosition, Setup.mix_messageCost, component, readSetup_messageCost,
    price, charge]

end HelperPlan

/-- A sufficient form of equation (12). One law of plans for each k
must work for every H, every order and every list of targets, including
different targets at different steps. There is no reference here to a
secret, a perfect scheme, a limiting array or an auxiliary entropy profile. -/
def MessageBudget : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (n : ℕ) (p : PMF (Fin n)) (f : Fin n → HelperPlan (canonicalCodec k)),
    ∀ H : Finset (Participant k) → ℝ, H ∅ = 0 → Monotone H →
    (∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B) →
    ∀ c : ℕ, (∑ x, H {x}) ≤ (c : ℝ) * (blockSize k : ℝ)^2 →
    ∀ (π : Equiv.Perm (Row k)) (T : Row k → Finset (Row k)),
      (∑ i, HelperPlan.price p f H (T i) (π i)
        ((Prefix.first (rows k) i.val).map π.toEmbedding)) ≤ 225 * (4 * (k : ℝ)) * c

/-- Actual deals supply normalized set functions, including at the empty set. -/
theorem Deal.H_empty {P : Type} (d : Deal P) (hf : pmfEntropy d.μ ≠ ⊤) :
    d.H ∅ = 0 := by
  have h : d.H ∅ = pmfEntropyReal (d.μ.map (fun _ => ())) := by
    apply entropy_of_same_fibers d.μ hf
    intro a b
    simp [Deal.view_eq_iff]
  rw [h]
  simp [pmfEntropyReal, pmfEntropy]

/-- The worst target can be chosen separately for every key and set of
already observed keys. No compatible maximizer across targets is needed. -/
theorem profiles_of_message_budget (budget : MessageBudget) : PhysicalToProfiles := by
  obtain ⟨k₀, h⟩ := budget
  refine ⟨max 2 k₀, ?_⟩
  intro k hk c d hf hd low
  obtain ⟨n, p, f, hp⟩ := h k (by omega)
  let u := HelperPlan.experiment d hf p f
  have hh : (∑ x, d.H {x}) ≤ (c : ℝ) * (blockSize k : ℝ)^2 := by
    have hlow := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) low
    unfold Deal.total at hlow
    rw [ENNReal.toReal_sum (fun i _ => show d.cost i ≠ ⊤ from pmfEntropy_map_ne_top d.μ
      (d.share i) hf)] at hlow
    simpa [d.H_singleton hf] using hlow
  have bound := hp d.H (d.H_empty hf) (d.H_mono hf) (d.H_submodular hf) c hh
  have hmax (i : Row k) (A : Finset (Row k)) :
      ∃ T : Finset (Row k), ∀ S, u.messageCost S i A ≤ u.messageCost T i A := by
    obtain ⟨T, _, ht⟩ := exists_max_image univ (fun S => u.messageCost S i A) univ_nonempty
    exact ⟨T, fun S => ht S (mem_univ _)⟩
  choose target htarget using hmax
  let D := fun i A => u.messageCost (target i A) i A
  refine Setup.reduce_to_profiles (k := k) u (by omega)
    (HelperPlan.experiment_implements d hf p f hd) c D (fun i A _ =>
      nonneg_cmi u.μ _ _ _ u.entropyFinite) (fun T _ i A _ => htarget i A T) ?_
    (HelperPlan.experiment_tc d hf p f c low)
  intro π
  have ht := bound π (fun i => target (π i) ((Prefix.first (rows k) i.val).map π.toEmbedding))
  simp only [← HelperPlan.messageCost_eq_price p f d hf] at ht
  exact ht

/-- Both inputs are visible. -/
theorem average_of_budget_and_obstruction (budget : MessageBudget)
    (obstruction : CliqueObstruction) : AverageGoal :=
  average_of_profiles_and_obstruction (profiles_of_message_budget budget) obstruction

theorem maximum_of_budget_and_obstruction (budget : MessageBudget)
    (obstruction : CliqueObstruction) : MaximumGoal :=
  maximum_of_average (average_of_budget_and_obstruction budget obstruction)

end UniversalClique
