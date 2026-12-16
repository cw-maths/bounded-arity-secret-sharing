module

public import UniversalClique.HiddenPosteriorSlices

/-!
# The first comparison of (7) with a hidden outside density

For fixed finite public decoder bits, a hidden multiplier may read the
raw latent value and outside zero copies. After approximating the rest
of the density by native marks, exchange target zero copies with fresh
probes. The depth bound does not depend on the outside count or the
native mark and record alphabets.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy
open scoped Classical

theorem hidden_posterior (G : Type) [Fintype G] (e : ℕ) (C δ : ℝ)
    (hc : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [DecidableEq I]
      [Fintype W] [Fintype X] [Fintype Y]
      (r : W → ℝ) (p : W → I → X → ℝ)
      (f : Bool → W → (I → Option X) → Y) (S : Finset I)
      (R A q : Space I W X D → ℝ) (g : Space I W X D → G) (ε : ℝ),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) →
      (∀ w i a, 0 ≤ p w i a) → (∀ w i, ∑ a, p w i a = 1) →
      (∀ z, 0 ≤ q z) → VisibleInput S e R → VisibleInput S e g →
      Reads (block (read f) univ e) A →
      (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, 0 ≤ A z ∧ A z ≤ C) →
      (∑ z, |q z - product r p z * (A z * R z)|) ≤ ε →
      ∃ k : Fin D, e ≤ k.val ∧ k.val < N ∧ ∀ (V : Type) [Fintype V]
        (x : Space I W X D → V), Reads (block (read f) univ k.val) x →
          posteriorGap q g x (block (read f) S k.val) ≤ 2 * ε + δ := by
  let L := 2 * (Fintype.card G : ℝ) * C
  let η := δ / (L + 1)
  have hl : 0 ≤ L := by unfold L; positivity
  have hη : 0 < η := by unfold η; positivity
  have hcost : 4 * (Fintype.card G : ℝ) * (C * η / 2) ≤ δ := by
    have ht : (L + 1) * η = δ := mul_div_cancel₀ _ (by positivity)
    rw [show 4 * (Fintype.card G : ℝ) * (C * η / 2) = L * η by unfold L; ring]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq ht
  obtain ⟨M,hM,H⟩ := stable_depth (Fintype.card G) η hη
  refine ⟨e+M,by omega,?_⟩
  intro D hD I W X Y _ _ _ _ _ r p f S R A q g ε hr hr1 hp hp1 hq hR hg ha hbR hbA herr
  let ρ := product (D := D) r p
  let m := read (D := D) f
  let s (a : G) (z : Space I W X D) := R z * atom g a z
  let h (_a : G) (i : ℕ) := block m S (e+i)
  have hρ : ∀ z, 0 ≤ ρ z := product_nn r p hr hp
  have hρ1 : ∑ z, ρ z = 1 := product_sum r p hr1 hp1
  have hs (a z) : 0 ≤ s a z ∧ s a z ≤ 1 :=
    ⟨mul_nonneg (hbR z).1 (atom_bounds g a z).1,
      (mul_le_of_le_one_left (atom_bounds g a z).1 (hbR z).2).trans (atom_bounds g a z).2⟩
  have hm (a i) : Reads (h a (i+1)) (h a i) := block_refines m S (by omega)
  obtain ⟨j,hj⟩ := H G univ (fun a i => energy ρ (s a) (h a i)) card_univ.le
    (energy_bounds ρ s h _ hρ hρ1 (fun a _ => hs a))
    (fun a _ => energy_mono ρ s h hρ hm a)
  let k : Fin D := ⟨e+j.val,by omega⟩
  have he : e ≤ k.val := Nat.le_add_right _ _
  refine ⟨k,he,by simp [k],?_⟩
  intro V _ x hx
  let c := block m S k.val
  have hy : Reads (block m univ k.val) (fun z => (x z,c z)) := by
    intro z z' hh
    exact Prod.ext (hx z z' hh) (display_reads m
      (fun _ _ hz => ⟨hz.1,subset_univ _⟩) z z' hh)
  have hA : Reads (block m univ k.val) A :=
    fun z z' hh => ha _ _ (block_refines m univ he z z' hh)
  refine (posterior_slices ρ A R q g x c ε (C * η / 2) hρ hq
    (fun z => (hbR z).1) herr ?_).trans (add_le_add le_rfl hcost)
  intro a
  have hv : VisibleInput S e (s a) := by
    intro z z' hh
    simp only [s,atom,hR z z' hh,hg z z' hh]
  have hA' (z) : |A z| ≤ C := (abs_of_nonneg (hbA z).1).trans_le (hbA z).2
  exact (hidden_tilt r p f S (s a) A _ k hr hr1 hp hp1 he hv hA hy hA' hc).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hj a (mem_univ a)) hc) (by norm_num))

end UniversalClique.Replica
