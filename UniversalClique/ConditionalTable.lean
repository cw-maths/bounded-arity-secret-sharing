module

public import UniversalClique.Extraction
public import UniversalClique.Submodularity
public import UniversalClique.PhysicalBudget

/-!
# Conditional entropy on actual observations

The physical budget uses the function H(A) = H(X_A, X_D) - H(X_D) with
one fixed coalition D. Here we verify the required polymatroid properties
on countable probability spaces.
-/

@[expose] public section

namespace UniversalClique
open BoundedArity Finset
open scoped ENNReal

variable {Ω X Y : Type}

/-- No entropy is gained by observing a function of an existing view. -/
theorem entropy_of_factor (μ : PMF Ω) (hμ : pmfEntropy μ ≠ ⊤)
    {x : Ω → X} {y : Ω → Y} (hf : x.FactorsThrough y) :
    pmfEntropyReal (μ.map x) ≤ pmfEntropyReal (μ.map y) := by
  classical
  obtain ⟨w, _⟩ := μ.support_nonempty
  let f := Function.extend y x (fun _ => x w)
  have he : f ∘ y = x := funext fun a => hf.extend_apply (fun _ => x w) a
  have hh := pmfEntropy_map_le (μ.map y) f
  rw [PMF.map_comp, he] at hh
  exact ENNReal.toReal_mono (pmfEntropy_map_ne_top _ _ hμ) hh

theorem entropy_of_same_fibers (μ : PMF Ω) (hμ : pmfEntropy μ ≠ ⊤)
    {x : Ω → X} {y : Ω → Y} (h : ∀ a b, x a = x b ↔ y a = y b) :
    pmfEntropyReal (μ.map x) = pmfEntropyReal (μ.map y) :=
  le_antisymm (entropy_of_factor μ hμ fun a b => (h a b).mpr)
    (entropy_of_factor μ hμ fun a b => (h a b).mp)

namespace Deal

variable {P : Type} [DecidableEq P] (d : Deal P)

noncomputable def H (A : Finset P) : ℝ := pmfEntropyReal (d.μ.map (d.view A))

noncomputable def condH (D A : Finset P) : ℝ := d.H (A ∪ D) - d.H D

variable (hμ : pmfEntropy d.μ ≠ ⊤)

include hμ in
omit [DecidableEq P] in
theorem H_mono : Monotone d.H := by
  intro A B h
  apply entropy_of_factor d.μ hμ
  intro a b he
  exact d.view_eq_iff.mpr fun p hp => d.view_eq_iff.mp he p (h hp)

include hμ in
omit [DecidableEq P] in
theorem H_singleton (i : P) : d.H {i} = (d.cost i).toReal := by
  apply entropy_of_same_fibers d.μ hμ
  intro a b
  simp [view_eq_iff]

include hμ in
theorem H_submodular (A B : Finset P) :
    d.H (A ∪ B) + d.H (A ∩ B) ≤ d.H A + d.H B := by
  have hh := nonneg_cmi d.μ (d.view A) (d.view B) (d.view (A ∩ B)) hμ
  have h1 : pmfEntropyReal (d.μ.map (fun w => (d.view A w, d.view (A ∩ B) w))) = d.H A := by
    apply entropy_of_same_fibers d.μ hμ
    intro a b
    rw [Prod.mk.injEq]
    exact ⟨And.left, fun h => ⟨h, d.view_eq_iff.mpr fun p hp =>
      d.view_eq_iff.mp h p (Finset.mem_inter.mp hp).1⟩⟩
  have h2 : pmfEntropyReal (d.μ.map (fun w => (d.view B w, d.view (A ∩ B) w))) = d.H B := by
    apply entropy_of_same_fibers d.μ hμ
    intro a b
    rw [Prod.mk.injEq]
    exact ⟨And.left, fun h => ⟨h, d.view_eq_iff.mpr fun p hp =>
      d.view_eq_iff.mp h p (Finset.mem_inter.mp hp).2⟩⟩
  have h3 : pmfEntropyReal (d.μ.map
      (fun w => (d.view A w, d.view B w, d.view (A ∩ B) w))) = d.H (A ∪ B) := by
    apply entropy_of_same_fibers d.μ hμ
    intro a b
    simp only [Prod.mk.injEq, view_eq_iff, mem_union, mem_inter]
    grind
  unfold cmi at hh
  rw [h1, h2, h3] at hh
  change 0 ≤ d.H A + d.H B - d.H (A ∩ B) - d.H (A ∪ B) at hh
  linarith

theorem condH_empty (D : Finset P) : d.condH D ∅ = 0 := by simp [condH]

include hμ in
theorem condH_mono (D : Finset P) : Monotone (d.condH D) := by
  intro A B h
  exact sub_le_sub (d.H_mono hμ (union_subset_union h (Subset.refl D))) le_rfl

include hμ in
theorem condH_submodular (D A B : Finset P) :
    d.condH D (A ∪ B) + d.condH D (A ∩ B) ≤ d.condH D A + d.condH D B := by
  have hx := d.H_submodular hμ (A ∪ D) (B ∪ D)
  rw [show (A ∪ D) ∪ (B ∪ D) = (A ∪ B) ∪ D by ext; simp,
      show (A ∪ D) ∩ (B ∪ D) = (A ∩ B) ∪ D by ext; simp; tauto] at hx
  unfold condH
  linarith

include hμ in
theorem condH_singleton (D : Finset P) (i : P)
    :
    d.condH D {i} ≤ (d.cost i).toReal := by
  rw [← d.H_singleton hμ i, condH]
  have hn : 0 ≤ d.H ({i} ∩ D) := ENNReal.toReal_nonneg
  linarith [d.H_submodular hμ {i} D]

end Deal

/-- Equation (13) on the actual physical sites, for every fixed public
coalition D (in particular selectors and lower helpers). -/
theorem conditional_budget {k : ℕ} (d : Deal (Participant k))
    (hμ : pmfEntropy d.μ ≠ ⊤) (D : Finset (Participant k))
    (c : ℕ) (low : d.total ≤ ↑(c * blockSize k ^ 2)) :
    PhysicalBudget.average (d.condH D) ≤ (225 / 4 : ℝ) * c * (4 * (k : ℝ)) ^ 2 := by
  refine PhysicalBudget.average_le (d.condH D) (fun i => (d.cost i).toReal) c
    (d.condH_mono hμ D) (d.condH_submodular hμ D) (d.condH_empty D)
    (d.condH_singleton hμ D) ?_
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) low
  unfold Deal.total at h
  rw [ENNReal.toReal_sum (fun i _ => show d.cost i ≠ ⊤ from pmfEntropy_map_ne_top d.μ (d.share i) hμ)] at h
  simpa using h

end UniversalClique
