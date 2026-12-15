module

public import UniversalClique.NestedDepth
public import UniversalClique.AtomDepth

/-!
# Nested stabilization for finite output laws

At the coarse depth d, freeze a second family of outputs. Its alphabet
and its required tolerance may depend on d. All atoms in the second
family stabilize at a common step while the predictions for the first
family change little over the entire interval.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset
open scoped Classical

theorem nested_atoms (J K A : Type) [Fintype J] [Fintype K] [Fintype A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] (ε : ℝ) (hε : 0 < ε)
    (δ : ℕ → ℝ) (hδ : ∀ d, 0 < δ d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (Ω H L : Type) [Fintype Ω] (p : Ω → ℝ)
      (x : J → Ω → A) (y : ∀ d, K → Ω → B d) (h : J → ℕ → Ω → H) (l : K → ℕ → Ω → L),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      (∀ i d, Reads (h i (d+1)) (h i d)) → (∀ i d, Reads (l i (d+1)) (l i d)) →
      ∃ d k : ℕ, d ≤ k ∧ k < D ∧
        (∀ i a, Real.sqrt (energy p (atom (x i) a) (h i (k+1)) -
          energy p (atom (x i) a) (h i d)) ≤ ε) ∧
        (∀ i b, Real.sqrt (energy p (atom (y d i) b) (l i (k+1)) -
          energy p (atom (y d i) b) (l i k)) ≤ δ d) := by
  let M (d) := Fintype.card (K × B d)
  let e (d) : Fin (M d) ≃ K × B d := (Fintype.equivFin _).symm
  obtain ⟨D,hD,hs⟩ := nested_depth (Fintype.card (J × A)) ε hε M δ hδ
  refine ⟨D,hD,?_⟩
  intro Ω H L _ p x y h l hp hn hr hl
  let X (j : J × A) := atom (x j.1) j.2
  let U (j : J × A) := h j.1
  let E (j : J × A) (k : ℕ) := energy p (X j) (U j k)
  let Y (d) (a : Fin (M d)) := atom (y d (e d a).1) (e d a).2
  let V (d) (a : Fin (M d)) := l (e d a).1
  let F (d) (a : Fin (M d)) (k : ℕ) := energy p (Y d a) (V d a k)
  have hU (j k) : Reads (U j (k+1)) (U j k) := hr j.1 k
  have hV (d a k) : Reads (V d a (k+1)) (V d a k) := hl (e d a).1 k
  obtain ⟨d,k,hd,hk,hx,hy⟩ := hs _ univ E F card_univ.le
    (energy_bounds p X U _ hp hn (fun _ _ => atom_bounds _ _))
    (fun j _ => monotone_nat_of_le_succ (energy_mono p X U hp hU j))
    (fun d a => energy_bounds p (Y d) (V d) univ hp hn
      (fun _ _ => atom_bounds _ _) a (mem_univ _))
    (fun d a => monotone_nat_of_le_succ (energy_mono p (Y d) (V d) hp (hV d) a))
  refine ⟨d,k,hd,hk,fun i a => hx (i,a) (mem_univ _),?_⟩
  intro i b
  simpa only [F,Y,V,Equiv.apply_symm_apply] using hy ((e d).symm (i,b))

end UniversalClique.FiniteScore
