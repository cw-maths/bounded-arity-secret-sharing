module

public import UniversalClique.PosteriorCoarse
public import UniversalClique.StableDepth

/-!
# A common public depth for changing comparison laws

The split reference can change as more outsiders are used. Only the
public observations with decoder probes need to agree across steps.
The public and native alphabets may grow arbitrarily fast with the step.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω Ω' G H C : Type} [Fintype Ω] [Fintype Ω'] [Fintype G] [Fintype H]

/-- The prediction energies depend only on the joint law of the probes
and the public observation, even if the two sample spaces differ. -/
theorem posterior_energy_eq (p : Ω → ℝ) (q : Ω' → ℝ) (g : Ω → G) (g' : Ω' → G)
    (h : Ω → H) (h' : Ω' → H)
    (he : marginal p (fun z => (g z,h z)) = marginal q (fun z => (g' z,h' z)))
    (a : G) : energy p (atom g a) h = energy q (atom g' a) h' := by
  have hs : marginal p h = marginal q h' := by
    have hl : marginal (marginal p (fun z => (g z,h z))) Prod.snd = marginal p h :=
      funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p _ Prod.snd)
    have hr : marginal (marginal q (fun z => (g' z,h' z))) Prod.snd = marginal q h' :=
      funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) q _ Prod.snd)
    rw [← hl,he,hr]
  let f := fun t => (marginal q (fun z => (g' z,h' z)) (a,t) / marginal q h' t)^2
  simp only [energy,pred_atom_ratio,he,hs]
  exact (marginal_sum p h f).symm.trans (by rw [hs]; exact marginal_sum q h' f)

omit [Fintype H] in
private theorem energy_refines (p y : Ω → ℝ) (h : Ω → H) (c : Ω → C)
    (hp : ∀ z, 0 ≤ p z) (hc : Reads c h) :
    energy p y h ≤ energy p y c := by
  rw [← sub_nonneg, ← step p y h c hp hc]
  exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)

/-- An intermediate display c can be discarded for some candidate h.
The only cross-stage compatibility is the joint public marginal in
`link`. In particular the native records x need not be nested. -/
theorem posterior_depth (G : Type) [Fintype G] (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (Ω H C X : ℕ → Type) [∀ d, Fintype (Ω d)] [∀ d, Fintype (H d)]
        [∀ d, Fintype (C d)] [∀ d, Fintype (X d)]
        (p : ∀ d, Ω d → ℝ) (g : ∀ d, Ω d → G) (x : ∀ d, Ω d → X d)
        (h : ∀ d, Ω d → H d) (c : ∀ d, Ω d → C d),
        (∀ d ≤ D, ∀ z, 0 ≤ p d z) → (∀ d ≤ D, ∑ z, p d z = 1) →
        (∀ d < D, Reads (c d) (h d)) →
        (∀ d < D, ∃ j : Ω (d+1) → C d, Reads (h (d+1)) j ∧
          marginal (p d) (fun z => (g d z,c d z)) =
            marginal (p (d+1)) (fun z => (g (d+1) z,j z))) →
        ∃ d < D, posteriorGap (p d) (g d) (x d) (h d) ≤
          posteriorGap (p d) (g d) (x d) (c d) + η := by
  let N := Fintype.card G
  let δ := η / ((N : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD,H⟩ := stable_depth N δ hδ
  refine ⟨D,hD,?_⟩
  intro Ω H' C X _ _ _ _ p g x h c hp hp1 hc link
  let U (a : G) (d : ℕ) := energy (p d) (atom (g d) a) (h d)
  let E (a : G) (d : ℕ) := U a (min d D)
  have hU (a : G) (d : ℕ) (hd : d ≤ D) : 0 ≤ U a d ∧ U a d ≤ 1 := by
    refine ⟨sum_nonneg fun z _ => mul_nonneg (hp d hd z) (sq_nonneg _),
      le_trans ?_ (hp1 d hd).le⟩
    refine sum_le_sum fun z _ => mul_le_of_le_one_right (hp d hd z) ?_
    obtain ⟨h₀,h₁⟩ := pred_bounds (p d) _ (h d) (hp d hd) (atom_bounds (g d) a) z
    nlinarith
  have hstep (a : G) (d : ℕ) (hd : d < D) :
      energy (p d) (atom (g d) a) (c d) ≤ U a (d+1) := by
    obtain ⟨j,hj,he⟩ := link d hd
    rw [posterior_energy_eq _ _ _ _ _ _ he]
    exact energy_refines _ _ j _ (hp _ hd) hj
  have hm (a : G) (d : ℕ) : E a d ≤ E a (d+1) := by
    by_cases hd : d < D
    · simp only [E,min_eq_left hd.le,min_eq_left (Nat.succ_le_of_lt hd)]
      exact (energy_refines _ _ _ _ (hp d hd.le) (hc d hd)).trans (hstep a d hd)
    simp only [E,min_eq_right (le_of_not_gt hd),min_eq_right (show D ≤ d+1 by omega),le_refl]
  obtain ⟨d,hd⟩ := H G univ E card_univ.le
    (fun a _ _ => hU a _ (min_le_right _ _)) (fun a _ => hm a)
  have he (a : G) : Real.sqrt
      (energy (p d.val) (atom (g d.val) a) (c d.val) - U a d.val) ≤ δ := by
    have h' := hd a (mem_univ _)
    simp only [E,min_eq_left d.isLt.le,min_eq_left (Nat.succ_le_of_lt d.isLt)] at h'
    exact (Real.sqrt_le_sqrt (sub_le_sub (hstep a _ d.isLt) le_rfl)).trans h'
  refine ⟨d.val,d.isLt,(posterior_coarse _ _ (x d.val) _ _ _ δ (hp _ d.isLt.le)
    (hp1 _ d.isLt.le) (hc _ d.isLt) he le_rfl).trans (add_le_add le_rfl ?_)⟩
  have hl := mul_le_mul_of_nonneg_right
    (show (Fintype.card G : ℝ) ≤ (N : ℝ) + 1 from le_add_of_nonneg_right zero_le_one) hδ.le
  have ht : ((N : ℝ) + 1) * δ = η := mul_div_cancel₀ _ (by positivity)
  linarith only [hη,ht,hl]

end UniversalClique.FiniteScore
