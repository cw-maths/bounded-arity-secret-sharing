module

public import UniversalClique.NativeTargetCost
public import UniversalClique.SplitMixture

/-!
# Restricting the sampled physical assignment

The names of the desired roles may depend on the grid injection.
Restricting the independent uniform physical assignment to those roles
still gives the uniform injection used by the mixed replica experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset RelativeEntropy Grid
open scoped Classical

theorem uniform_restriction {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty (B ↪ C)] (e : A ↪ B) (F : (A ↪ C) → ℝ) :
    (∑ b : B ↪ C, (Fintype.card (B ↪ C) : ℝ)⁻¹ * F (e.trans b)) =
      ∑ a, (Fintype.card (A ↪ C) : ℝ)⁻¹ * F a := by
  let w := fun _ : B ↪ C => (Fintype.card (B ↪ C) : ℝ)⁻¹
  let q := marginal w (fun b => e.trans b)
  have hc (a a' : A ↪ C) : q a = q a' := by
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair a a' a.injective a'.injective
    let σ : Equiv.Perm (B ↪ C) := Equiv.embeddingCongr (Equiv.refl _) π
    refine Fintype.sum_equiv σ _ _ fun b => ?_
    have he : e.trans (σ b) = a' ↔ e.trans b = a := by
      constructor
      · intro h
        exact Function.Embedding.ext fun i => π.injective
          ((congrArg (fun z : A ↪ C => z i) h).trans (hπ i).symm)
      intro h
      exact Function.Embedding.ext fun i =>
        (congrArg π (congrArg (fun z : A ↪ C => z i) h)).trans (hπ i)
    simp only [he,w]
  have hn : ∑ a, q a = 1 := by
    have h := marginal_sum w (fun b => e.trans b) (fun _ => 1)
    simp only [mul_one] at h
    refine h.trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hq (a) : q a = (Fintype.card (A ↪ C) : ℝ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
      (sum_congr (s₁ := univ) rfl (fun b _ => hc a b)).trans hn
  exact (marginal_sum w (fun b => e.trans b) F).symm.trans
    (sum_congr rfl fun a _ => congrArg (· * F a) (hq a))

variable {n d k R : ℕ} {P E : Type}

abbrev Layout (n d R : ℕ) (P E : Type) :=
  Assignment 1 R P → (FiniteScore.Role n d ↪ P ⊕ E)

def restrictSample (e : Layout n d R P E) (j : Selection P E k R) : FiniteScore.Sample n d k :=
  (e j.2).trans j.1

theorem selection_restriction [Fintype P] [Fintype E] (e : Layout n d R P E)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
    (F : FiniteScore.Sample n d k → ℝ) :
    (∑ j : Selection P E k R, (Fintype.card (Selection P E k R) : ℝ)⁻¹ *
      F (restrictSample e j)) = ∑ a, (Fintype.card (FiniteScore.Sample n d k) : ℝ)⁻¹ * F a := by
  obtain ⟨j⟩ := selection_nonempty hP hk
  let _ : Nonempty (AssignmentKeys P E k) := ⟨j.1⟩
  let _ : Nonempty (Assignment 1 R P) := ⟨j.2⟩
  rw [Fintype.sum_prod_type,sum_comm]
  have h (a : Assignment 1 R P) := uniform_restriction (e a) F
  simp only [Selection,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_assoc,restrictSample,
    ← mul_sum] at *
  rw [mul_sum (a := (Fintype.card (AssignmentKeys P E k) : ℝ)⁻¹)]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- Place the target roles at the physical keys selected by the grid.
Only the size of the role set is needed to complete this assignment. -/
theorem layout_exists {m D : ℕ} [Fintype P] [Fintype E]
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ FiniteScore.Role n d)
    (hc : Fintype.card (FiniteScore.Role n d) ≤ Fintype.card P + Fintype.card E) :
    ∃ e : Layout n d R P E, ∀ j : Selection P E k R,
      a.trans (restrictSample e j) = keyTargets j.1 f j.2 ∧
      (univ.map a).map (restrictSample e j) = selected f j := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (FiniteScore.Role n d) ≤ Fintype.card (P ⊕ E) by simpa using hc)
  let g : Assignment 1 R P → Fin m → P ⊕ E := fun u i => Sum.inl (u (target f i))
  have hg (u) : Function.Injective (g u) := by
    intro i j h
    exact congrArg Prod.snd (Sum.inl.inj (f.injective (u.injective (Sum.inl.inj h))))
  choose π hπ using fun u => Equiv.Perm.exists_extending_pair (a.trans b) (g u)
    (a.trans b).injective (hg u)
  let e : Layout n d R P E := fun u => b.trans (π u).toEmbedding
  refine ⟨e,fun j => ?_⟩
  have he : a.trans (restrictSample e j) = keyTargets j.1 f j.2 :=
    Function.Embedding.ext fun i => congrArg j.1 (hπ j.2 i)
  exact ⟨he,by rw [map_map,he]; rfl⟩

end UniversalClique.Native
