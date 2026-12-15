module

public import UniversalClique.AtomKernel
public import UniversalClique.PackedScores
public import UniversalClique.StableDepth

/-!
# A uniform observation depth for a finite list of outputs

Start with a prescribed number of already used layers. The number of
additional layers depends only on the index and output types and the
tolerance, independently of the size of the observed data.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset
open scoped Classical

theorem atom_depth (J A : Type) [Fintype J] [Fintype A] (e : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, e < D ∧ ∀ (Ω H : Type) [Fintype Ω] (p : Ω → ℝ)
      (x : J → Ω → A) (h : J → ℕ → Ω → H), (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      (∀ i d, Reads (h i (d+1)) (h i d)) →
      ∃ d : Fin D, e ≤ d.val ∧ ∀ i a,
        Real.sqrt (energy p (atom (x i) a) (h i (d.val+1)) -
          energy p (atom (x i) a) (h i d.val)) ≤ δ := by
  obtain ⟨N,hN,hs⟩ := stable_depth (Fintype.card (J × A)) δ hδ
  refine ⟨e+N,by omega,?_⟩
  intro Ω H _ p x h hp hn hr
  let X (j : J × A) := atom (x j.1) j.2
  let H' (j : J × A) (d : ℕ) := h j.1 (e+d)
  let E (j : J × A) (d : ℕ) := energy p (X j) (H' j d)
  have hm (j d) : Reads (H' j (d+1)) (H' j d) := hr j.1 (e+d)
  obtain ⟨d,hd⟩ := hs _ univ E (card_univ.le)
    (energy_bounds p X H' _ hp hn (fun j _ => atom_bounds _ _))
    (fun j _ => energy_mono p X H' hp hm j)
  exact ⟨⟨e+d.val,Nat.add_lt_add_left d.isLt _⟩,Nat.le_add_right _ _,
    fun i a => hd (i,a) (mem_univ _)⟩

theorem tv_tolerance (J A : Type) [Fintype J] [Fintype A] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (Fintype.card (J → A) : ℝ) * (∑ _i : J, δ) / 2 ≤ ε := by
  let c := (Fintype.card (J → A) : ℝ) * Fintype.card J
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨ε / (c+1),by positivity,?_⟩
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  have he := mul_le_mul_of_nonneg_right (show c ≤ c+1 by linarith)
    (show 0 ≤ ε / (c+1) by positivity)
  rw [mul_div_cancel₀ _ (by positivity : c+1 ≠ 0)] at he
  change c * (ε / (c+1)) / 2 ≤ ε
  linarith

end UniversalClique.FiniteScore
