module

public import UniversalClique.ArrayLaw

/-!
# From single-coordinate replacement to the product law

For each coordinate assume that drawing it afresh from its kernel
preserves the law of the observed array and vertex. Successive
replacements then give the whole conditional product.
-/

@[expose] public section

namespace UniversalClique.ArrayModel

theorem refresh_all {W V I A : Type} [Fintype W] [Fintype A] [Fintype I] [d : DecidableEq I]
    (p : W → ℝ) (v : W → V) (a : W → I → A) (q : V → I → A → ℝ)
    (hq : ∀ u k, ∑ x, q u k x = 1)
    (hf : ∀ k (g : V × (I → A) → ℝ),
      (∑ w, p w * g (v w, a w)) =
        ∑ w, p w * ∑ x, q (v w) k x * g (v w, Function.update (a w) k x))
    (g : V × (I → A) → ℝ) :
    (∑ w, p w * g (v w, a w)) =
      ∑ w, p w * ∑ x : I → A, (∏ k, q (v w) k (x k)) * g (v w, x) := by
  have hd : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  classical
  have hl (l : List I) (f : V × (I → A) → ℝ) :
      (∑ w, p w * f (v w, a w)) =
        ∑ w, p w * ReadTwo.integrate (q (v w)) l (fun y => f (v w, y)) (a w) := by
    induction l generalizing f with
    | nil => rfl
    | cons k l ih =>
      simp only [ReadTwo.integrate]
      exact (hf k f).trans (ih fun z => ∑ x, q z.1 k x * f (z.1, Function.update z.2 k x))
  refine (hl Finset.univ.toList g).trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [integrate_product (q (v w)) (hq (v w))]

end UniversalClique.ArrayModel
