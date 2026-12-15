module

public import UniversalClique.Mixture
public import UniversalClique.ConditionalTable

/-!
# Conditional information in a public mixture

The public tag is learned in every conditioning context. Thus the tag's
entropy cancels, and each conditional information is the weighted average
of its values in the component experiments.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

variable {I : Type} [Fintype I] {Ω : I → Type} {X Y Z : Type}

theorem taggedLaw_view_entropy (p : PMF I) (q : ∀ i, PMF (Ω i)) (h : ∀ i, pmfEntropy (q i) ≠ ⊤)
    (x : (Σ i, Ω i) → X) (hx : ∀ a b, x a = x b → a.1 = b.1) :
    pmfEntropyReal ((taggedLaw p q).map x) = pmfEntropyReal p +
      ∑ i, (p i).toReal * pmfEntropyReal ((q i).map (x ∘ Sigma.mk i)) := by
  let y : (Σ i, Ω i) → (Σ _ : I, X) := fun w => ⟨w.1, x w⟩
  let Q : I → PMF X := fun i => (q i).map (x ∘ Sigma.mk i)
  have he : (taggedLaw p q).map y = taggedLaw p (Ω := fun _ => X) Q := by
    rw [taggedLaw, PMF.map_bind, taggedLaw]
    simp only [Q, PMF.map_comp]
    rfl
  have hQ (i : I) : pmfEntropy (Q i) ≠ ⊤ := pmfEntropy_map_ne_top _ _ (h i)
  rw [entropy_of_same_fibers (taggedLaw p q) (taggedLaw_finite _ _ h) (x := x) (y := y)
    (fun a b => by simp [y]; exact fun e => hx a b e), he]
  unfold pmfEntropyReal
  rw [taggedLaw_entropy, tsum_fintype, ENNReal.toReal_add (pmfEntropy_ne_top _)
    (ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (p.apply_ne_top i) (hQ i)),
    ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (p.apply_ne_top i) (hQ i))]
  simp only [ENNReal.toReal_mul, Q]

theorem taggedLaw_cmi (p : PMF I) (q : ∀ i, PMF (Ω i)) (h : ∀ i, pmfEntropy (q i) ≠ ⊤)
    (x : (Σ i, Ω i) → X) (y : (Σ i, Ω i) → Y) (z : (Σ i, Ω i) → Z)
    (hz : ∀ a b, z a = z b → a.1 = b.1) :
    cmi (taggedLaw p q) x y z = ∑ i, (p i).toReal *
      cmi (q i) (x ∘ Sigma.mk i) (y ∘ Sigma.mk i) (z ∘ Sigma.mk i) := by
  unfold cmi
  rw [taggedLaw_view_entropy p q h _ (fun a b e => hz a b (congrArg Prod.snd e)),
    taggedLaw_view_entropy p q h _ (fun a b e => hz a b (congrArg Prod.snd e)),
    taggedLaw_view_entropy p q h _ hz, taggedLaw_view_entropy p q h _
      (fun a b e => hz a b (congrArg (fun t => t.2.2) e))]
  simp only [Function.comp_def, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

theorem cmi_of_same_fibers {W X' Y' Z' : Type} (μ : PMF W) (h : pmfEntropy μ ≠ ⊤)
    {x : W → X} {y : W → Y} {z : W → Z} {x' : W → X'} {y' : W → Y'} {z' : W → Z'}
    (hx : ∀ a b, x a = x b ↔ x' a = x' b) (hy : ∀ a b, y a = y b ↔ y' a = y' b)
    (hz : ∀ a b, z a = z b ↔ z' a = z' b) : cmi μ x y z = cmi μ x' y' z' := by
  unfold cmi
  congr 1
  · congr 1
    · congr 1
      · apply entropy_of_same_fibers μ h
        intro a b
        simp [hx, hz]
      · apply entropy_of_same_fibers μ h
        intro a b
        simp [hy, hz]
    · exact entropy_of_same_fibers μ h hz
  · apply entropy_of_same_fibers μ h
    intro a b
    simp [hx, hy, hz]

namespace Setup

variable {k : ℕ} (p : PMF I) (u : I → Setup k)

private theorem mix_givenKeys_fibers (A : Finset (Fin k)) (i : I) (a b : (u i).Ω) :
    (mix p u).givenKeys A ⟨i,a⟩ = (mix p u).givenKeys A ⟨i,b⟩ ↔
      (u i).givenKeys A a = (u i).givenKeys A b := by
  simp [givenKeys, Deal.view_eq_iff, mix]

theorem mix_dependence (j l : Fin k) (A : Finset (Fin k)) :
    (mix p u).dependence j l A = ∑ i, (p i).toReal * (u i).dependence j l A := by
  unfold dependence
  refine (taggedLaw_cmi p (fun i => (u i).μ) (fun i => (u i).entropyFinite)
    (fun w => (mix p u).share j w) (fun w => (mix p u).share l w)
    (fun w => (mix p u).givenKeys A w) (fun _ _ e => congrArg (fun t => t.1.1) e)).trans ?_
  apply sum_congr rfl
  intro i _
  congr 1
  apply cmi_of_same_fibers _ (u i).entropyFinite
  · intro a b; simp [mix]
  · intro a b; simp [mix]
  · exact mix_givenKeys_fibers p u A i

theorem mix_messageCost (T : Finset (Fin k)) (j : Fin k) (A : Finset (Fin k)) :
    (mix p u).messageCost T j A = ∑ i, (p i).toReal * (u i).messageCost T j A := by
  unfold messageCost
  refine (taggedLaw_cmi p (fun i => (u i).μ) (fun i => (u i).entropyFinite)
    (fun w => (mix p u).share j w) (fun w => (mix p u).msg T w)
    (fun w => (mix p u).givenKeys A w) (fun _ _ e => congrArg (fun t => t.1.1) e)).trans ?_
  apply sum_congr rfl
  intro i _
  congr 1
  apply cmi_of_same_fibers _ (u i).entropyFinite
  · intro a b; simp [mix]
  · intro a b; simp [mix]
  · exact mix_givenKeys_fibers p u A i

end Setup

end UniversalClique
