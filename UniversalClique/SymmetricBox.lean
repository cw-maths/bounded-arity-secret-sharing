module

public import UniversalClique.FiniteBox
public import Mathlib.Logic.Equiv.Basic

/-!
# Box estimates from row and column symmetries

Separate relabelings of the two sets of spare roles give the equal
moments needed for finite duplication. Choose the number of copies and
the tolerance on the four-edge moment before the law is specified.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

def BoxSymmetry {Ω : Type} {n : ℕ} (p : Ω → ℝ) (r : Fin n → Fin n → Ω → ℝ)
    (u v : Fin n → Ω → ℝ) : Prop :=
  ∀ π τ : Equiv.Perm (Fin n), ∃ σ : Ω ≃ Ω, (∀ z, p (σ z) = p z) ∧
    (∀ i j z, r i j (σ z) = r (π i) (τ j) z) ∧
    (∀ i z, u i (σ z) = u (π i) z) ∧ (∀ j z, v j (σ z) = v (τ j) z)

theorem symmetric_box {Ω : Type} [Fintype Ω] {n : ℕ} (p : Ω → ℝ)
    (r : Fin n → Fin n → Ω → ℝ) (u v : Fin n → Ω → ℝ) (b : ℝ)
    (hn : 0 < n) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hr : ∀ i j z, |r i j z| ≤ 1) (hu : ∀ i z, |u i z| ≤ 1)
    (hv : ∀ j z, |v j z| ≤ 1) (hsym : BoxSymmetry p r u v)
    (hb : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (∑ z, p z * (r i j z * (r i' j z * (r i j' z * r i' j' z)))) ≤ b)
    (hb0 : 0 ≤ b) (i j : Fin n) :
    (∑ z, p z * (r i j z * u i z * v j z))^2 ≤
      Real.sqrt (b + 1 / (n : ℝ)) + 1 / (n : ℝ) := by
  refine box_bound p r u v _ b hn hp hp1 hr hu hv ?_ ?_ hb hb0
  · intro k l
    obtain ⟨σ,hpσ,hrσ,huσ,hvσ⟩ := hsym (Equiv.swap k i) (Equiv.swap l j)
    rw [← Equiv.sum_comp σ (fun z => p z * (r k l z * u k z * v l z))]
    simp only [hpσ,hrσ,huσ,hvσ,Equiv.swap_apply_left]
  · intro k k' l l'
    obtain ⟨σ,hpσ,hrσ,huσ,_⟩ := hsym (Equiv.refl _) (Equiv.swap l l')
    rw [← Equiv.sum_comp σ (fun z => p z * (r k l z * r k' l z * (u k z * u k' z)))]
    simp only [hpσ,hrσ,huσ,Equiv.swap_apply_left,Equiv.refl_apply]

theorem box_accuracy (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧
      Real.sqrt (δ + 1 / (n : ℝ)) + 1 / (n : ℝ) ≤ ε^2 := by
  let d := ε^2 / 2
  let δ := d^2 / 2
  have hd : 0 < d := by unfold d; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : 0 < min δ d := lt_min hδ hd
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / min δ d)
  have hp : 0 < (n : ℝ) := (one_div_pos.mpr hm).trans hn
  have he : 1 / (n : ℝ) ≤ min δ d :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hm).mp hn).le)
  refine ⟨n,δ,Nat.cast_pos.mp hp,hδ,?_⟩
  have hs : Real.sqrt (δ + 1 / (n : ℝ)) ≤ d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hd.le,(add_le_add le_rfl (le_min_iff.mp he).1).trans_eq
      (show δ + δ = d^2 by unfold δ; ring)⟩
  exact (add_le_add hs (le_min_iff.mp he).2).trans_eq (by unfold d; ring)

end UniversalClique.FiniteScore
