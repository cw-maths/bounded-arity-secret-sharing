module

public import UniversalClique.GridResidual

/-!
# Testing projected-edge residuals against full endpoint records

Live relabelings transport both the prediction and the endpoint tests.
This lets the two finite Cauchy–Schwarz bounds use distinct copies,
paying for the possible repeated index at each step.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore
open scoped Classical

variable {n D : ℕ} {Ω Y A : Type} [Fintype Ω]
  (p : Ω → ℝ) (m : Marks n D Ω Y) (φ : Y → A)

theorem centered_perm (d : ℕ) (a : A) (π τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm Ω)
    (hpσ : ∀ z, p (σ z) = p z)
    (hm : ∀ S T z, m S T (σ z) = m (rename (permute D π) S) (rename (permute D τ) T) z)
    (i j : Fin n) (z : Ω) :
    centered p m φ d a i j (σ z) = centered p m φ d a (π i) (τ j) z := by
  have ht (w) : test m φ i j a (σ w) = test m φ (π i) (τ j) a w := by
    have he : edge m i j (σ w) = edge m (π i) (τ j) w := by
      rw [edge,hm,rename_point,rename_point]
      rfl
    exact congrArg (fun y => atom id a (φ y)) he
  exact congrArg₂ (· - ·) (ht z)
    (pred_symmetry p _ _ _ _ σ hpσ ht (view_perm m π τ σ hm i j d) z)

omit [Fintype Ω] in
theorem reads_extend {H : Type} (h : Ω → H) (f : Ω → ℝ) (hf : Reads h f)
    (hb : ∀ z, |f z| ≤ 1) : ∃ F : H → ℝ, (∀ y, |F y| ≤ 1) ∧ ∀ z, F (h z) = f z := by
  refine ⟨fun y => if hy : ∃ z, h z = y then f hy.choose else 0, ?_, ?_⟩
  · intro y
    dsimp only
    split
    · exact hb _
    simp
  intro z
  have hz : ∃ w, h w = h z := ⟨z,rfl⟩
  dsimp only
  rw [dite_eq_left hz]
  exact hf _ _ hz.choose_spec

theorem cut_bound (hn : 0 < n) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (h : Grid.Exchangeable p m) (d : Fin D) (a : A) (δ : ℝ) (hδ : 0 ≤ δ)
    (hen : ∀ i j, Real.sqrt (energy p (test m φ i j a) (view m i j (d.val+1)) -
        energy p (test m φ i j a) (view m i j d.val)) ≤ δ)
    (i j : Fin n) (f g : Ω → ℝ) (hf : Reads (row m i i) f) (hg : Reads (col m j j) g)
    (hfb : ∀ z, |f z| ≤ 1) (hgb : ∀ z, |g z| ≤ 1) :
    (∑ z, p z * (centered p m φ d.val a i j z * f z * g z))^2 ≤
      Real.sqrt (δ + 1 / (n : ℝ)) + 1 / (n : ℝ) := by
  obtain ⟨F,hF,hf'⟩ := reads_extend _ _ hf hfb
  obtain ⟨G,hG,hg'⟩ := reads_extend _ _ hg hgb
  let u := fun k z => F (row m i k z)
  let v := fun l z => G (col m j l z)
  have hs : BoxSymmetry p (centered p m φ d.val a) u v := by
    intro π τ
    obtain ⟨σ,hpσ,hm⟩ := h (permute D π) (permute D τ)
    exact ⟨σ,hpσ,centered_perm p m φ d.val a π τ σ hpσ hm,
      fun k z => congrArg F (row_perm m π τ σ hm i k z),
      fun l z => congrArg G (col_perm m π τ σ hm j l z)⟩
  have H := symmetric_box p (centered p m φ d.val a) u v δ hn hp hp1
    (centered_bound p m φ hp d.val a) (fun _ _ => hF _) (fun _ _ => hG _) hs
    (fun k k' l l' hk hl =>
      (four_bound p m φ hp hp1 h d a k k' l l' hk hl).trans (hen k l)) hδ i j
  simpa only [u,v,hf',hg'] using H

end UniversalClique.Grid
