module

public import UniversalClique.FibreKernel

/-!
# From rectangle tests to total variation

Any bounded test of a pair of observations is a sum of rectangle
tests, one for each value of the first observation. The loss in this
conversion is independent of the size of the second alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

theorem rectangle_tv {Ω H A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (u : Ω → B) (v : Ω → C) (ε : ℝ)
    (hr : ∀ a, ∀ f g : Ω → ℝ, Reads u f → Reads v g → (∀ z, |f z| ≤ 1) → (∀ z, |g z| ≤ 1) →
      |∑ z, p z * ((atom x a z - kernel p x h z a) * f z * g z)| ≤ ε) :
    MergeUpper.tv (marginal p (fun z => (x z,u z,v z)))
      (fun w => ∑ z, if (u z,v z) = w.2 then p z * kernel p x h z w.1 else 0) ≤
      (Fintype.card A : ℝ) * (Fintype.card B * ε) / 2 := by
  refine le_trans ?_ (kernel_tv p x h (fun z => (u z,v z)) (Fintype.card B * ε) ?_)
  · apply le_of_eq
    congr 1
    funext w
    refine sum_congr rfl fun z _ => ?_
    by_cases h : (u z,v z) = w.2 <;> simp [h]
  intro a t ht hb
  let F (b : B) (c : C) :=
    if e : ∃ z, (u z,v z) = (b,c) then t e.choose else 0
  have hF (b : B) (c : C) : |F b c| ≤ 1 := by
    unfold F
    split
    · exact hb _
    · simp
  have he (z : Ω) : F (u z) (v z) = t z := by
    have e : ∃ w, (u w,v w) = (u z,v z) := ⟨z,rfl⟩
    unfold F
    rw [dite_eq_left e]
    exact ht _ _ e.choose_spec
  let r := fun z => atom x a z - kernel p x h z a
  have decompose : (∑ z, p z * (r z * t z)) =
      ∑ b, ∑ z, p z * (r z * atom u b z * F b (v z)) := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp [atom, mul_ite, ite_mul, he]
  refine (congrArg abs decompose).le.trans ((abs_sum_le_sum_abs _ _).trans ?_)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun b _ =>
    hr a (atom u b) (F b ∘ v) ?_ (fun _ _ e => congrArg (F b) e) ?_ (fun z => hF b (v z))
  · intro z w e
    simp only [atom,e]
  · intro z
    rw [abs_of_nonneg (atom_bounds u b z).1]
    exact (atom_bounds u b z).2

end UniversalClique.FiniteScore
