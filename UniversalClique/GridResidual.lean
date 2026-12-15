module

public import UniversalClique.GridSides
public import UniversalClique.AtomDepth
public import UniversalClique.SymmetricBox

/-!
# Bounding the four-edge moment by an energy increment

Exchange the other live endpoints with the next layer. The three
other residuals then use only the enlarged projected records. This
step uses the projected edge marks, even though the endpoint tests
in the two Cauchy–Schwarz inequalities can use full records.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore

variable {n D : ℕ} {Ω Y A : Type} [Fintype Ω]
  (p : Ω → ℝ) (m : Marks n D Ω Y) (φ : Y → A)

def test (i j : Fin n) (a : A) := atom (φ ∘ edge m i j) a

def centered (d : ℕ) (a : A) (i j : Fin n) (z : Ω) :=
  test m φ i j a z - pred p (test m φ i j a) (view m i j d) z

theorem centered_bound (hp : ∀ z, 0 ≤ p z) (d : ℕ) (a : A) (i j : Fin n) (z : Ω) :
    |centered p m φ d a i j z| ≤ 1 := by
  have ht (w : Ω) : 0 ≤ test m φ i j a w ∧ test m φ i j a w ≤ 1 := atom_bounds _ _ w
  obtain ⟨h₁,h₂⟩ := ht z
  obtain ⟨h₃,h₄⟩ := pred_bounds p _ (view m i j d) hp ht z
  unfold centered
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem other_residuals (d : Fin D) (a : A) (i j : Fin n) (σ : Equiv.Perm Ω)
    (hm : ∀ S T z, m S T (σ z) = m (rename (exchange i d) S) (rename (exchange j d) T) z)
    {k l : Fin n} (hne : i ≠ k ∨ j ≠ l) :
    Reads (view m i j (d.val+1)) (centered p m φ d.val a k l ∘ σ) := by
  obtain ⟨hx,hv⟩ := (view_swap m i j d σ hm).2.2 k l hne
  intro x y h
  have he : edge m k l (σ x) = edge m k l (σ y) := hx x y h
  have eh := reads_pred p (test m φ k l a) (view m k l d.val) (σ x) (σ y) (hv x y h)
  unfold Function.comp centered
  rw [eh]
  exact congrArg (fun w => atom id a (φ w) - pred p (test m φ k l a) (view m k l d.val) (σ y)) he

theorem four_bound (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (h : Grid.Exchangeable p m) (d : Fin D) (a : A) (i i' j j' : Fin n)
    (hi : i ≠ i') (hj : j ≠ j') :
    let r := centered p m φ d.val a
    (∑ z, p z * (r i j z * (r i' j z * (r i j' z * r i' j' z)))) ≤
      Real.sqrt (energy p (test m φ i j a) (view m i j (d.val+1)) -
        energy p (test m φ i j a) (view m i j d.val)) := by
  intro r
  obtain ⟨σ,hpσ,hm⟩ := h (exchange i d) (exchange j d)
  obtain ⟨hx,hv,_⟩ := view_swap m i j d σ hm
  let g := fun z => r i' j z * (r i j' z * r i' j' z)
  have hg : Reads (view m i j (d.val+1)) (g ∘ σ) := by
    have hs (k l) (hk : i ≠ k ∨ j ≠ l) := other_residuals p m φ d a i j σ hm hk
    intro x y he
    exact congrArg₂ (· * ·) (hs i' j (Or.inl hi) x y he)
      (congrArg₂ (· * ·) (hs i j' (Or.inr hj) x y he) (hs i' j' (Or.inl hi) x y he))
  have hb (z) : |g z| ≤ 1 := by
    have bound (k l) : |r k l z| ≤ 1 := centered_bound _ _ _ hp _ _ _ _ _
    unfold g
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (bound i' j')).trans (bound i j'))).trans
        (bound i' j)
  have hf (z) : test m φ i j a (σ z) = test m φ i j a z := by
    exact congrArg (fun w => atom id a (φ w)) (hx z)
  have hs := swap_bound p (test m φ i j a) (view m i j d.val) (view m i j (d.val+1))
    g σ hp hp1 hpσ hf hv hg (view_mono m i j (Nat.le_succ _)) hb zero_le_one
  rw [one_mul] at hs
  exact (le_abs_self _).trans hs

end UniversalClique.Grid
