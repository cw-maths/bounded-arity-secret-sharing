module

public import UniversalClique.FiniteScore
public import UniversalClique.MergeUpper

/-!
# Composing a site kernel with a pair kernel

Attaching a common normalized kernel to two laws preserves their total
variation. The kernel can be specified freely outside the support of
the original site law, including by a product of local pair kernels.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω H A B Y : Type}

/-- Extend a kernel defined on observed fibres to a stochastic kernel
at every input, assigning a point mass at unobserved values. -/
theorem completion [Fintype B] [Nonempty B] (p : Ω → ℝ) (y : Ω → Y)
    (g : Ω → B → ℝ) (hr : Reads y g)
    (hg : ∀ z, 0 < p z → ∀ b, 0 ≤ g z b)
    (hg1 : ∀ z, 0 < p z → ∑ b, g z b = 1) :
    ∃ G : Y → B → ℝ, (∀ z, 0 < p z → G (y z) = g z) ∧
      (∀ a b, 0 ≤ G a b) ∧ (∀ a, ∑ b, G a b = 1) := by
  have ex (a : Y) : ∃ k : B → ℝ, (∀ z, 0 < p z → y z = a → k = g z) ∧
      (∀ b, 0 ≤ k b) ∧ ∑ b, k b = 1 := by
    by_cases h : ∃ z, 0 < p z ∧ y z = a
    · obtain ⟨w,hw,he⟩ := h
      exact ⟨g w,fun z _ hz => hr w z (he.trans hz.symm),hg w hw,hg1 w hw⟩
    obtain ⟨c⟩ := ‹Nonempty B›
    refine ⟨fun b => if b = c then 1 else 0,fun z hz he => (h ⟨z,hz,he⟩).elim,?_,?_⟩
    · intro b
      by_cases hb : b = c <;> simp [hb]
    simp
  choose G hG using ex
  exact ⟨G,fun z hz => (hG _).1 z hz rfl,fun a => (hG a).2.1,fun a => (hG a).2.2⟩

private theorem attach [Fintype Y] [Fintype B] (p q : Y → ℝ)
    (G : Y → B → ℝ) (hn : ∀ a b, 0 ≤ G a b) (hs : ∀ a, ∑ b, G a b = 1) :
    tv (fun w : B × Y => p w.2 * G w.2 w.1) (fun w => q w.2 * G w.2 w.1) =
      tv p q := by
  rw [tv,tv,Fintype.sum_prod_type,sum_comm]
  simp only [← sub_mul,abs_mul,abs_of_nonneg (hn _ _),← mul_sum,hs,mul_one]

private theorem triangle [Fintype Y] (p q r : Y → ℝ) : tv p r ≤ tv p q + tv q r := by
  rw [tv,tv,tv,← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => abs_sub_le _ _ _) (by norm_num)

variable [Fintype Ω] [Fintype H] [Fintype A] [Fintype B]

/-- The prescribed kernel G agrees with the original pair probabilities
on positive atoms. Its normalization on all possible inputs allows the
site approximation to give mass to additional site and base values. -/
theorem compose_given (p : Ω → ℝ) (h : Ω → H) (u : Ω → A) (v : Ω → B)
    (f : Ω → A → ℝ) (g : Ω → B → ℝ) (G : A × H → B → ℝ) (ε₁ ε₂ : ℝ)
    (hp : ∀ z, 0 ≤ p z) (he : ∀ z, 0 < p z → G (u z,h z) = g z)
    (hG : ∀ a b, 0 ≤ G a b) (hG1 : ∀ a, ∑ b, G a b = 1)
    (h1 : tv (marginal p (fun z => (v z,u z,h z)))
      (fun w => marginal (fun z => p z * g z w.1) (fun z => (u z,h z)) w.2) ≤ ε₁)
    (h2 : tv (marginal p (fun z => (u z,h z)))
      (fun w => marginal (fun z => p z * f z w.1) h w.2) ≤ ε₂) :
    tv (marginal p (fun z => (v z,u z,h z)))
      (fun w => marginal (fun z => p z * f z w.2.1) h w.2.2 * G w.2 w.1) ≤ ε₁ + ε₂ := by
  let y := fun z => (u z,h z)
  have eq : (fun w : B × A × H => marginal (fun z => p z * g z w.1) y w.2) =
      (fun w => marginal p y w.2 * G w.2 w.1) := by
    funext w
    rw [marginal,marginal,sum_mul]
    refine sum_congr rfl fun z _ => ?_
    by_cases hy : y z = w.2
    · rcases (hp z).eq_or_lt with hz|hz
      · simp [← hz]
      rw [ite_eq_left hy,ite_eq_left hy,← hy,he z hz]
    simp only [ite_eq_right hy,zero_mul]
  refine (triangle _ _ _).trans (add_le_add h1 ?_)
  rw [eq]
  exact (attach _ (fun w : A × H => marginal (fun z => p z * f z w.1) h w.2)
    G hG hG1).trans_le h2

end UniversalClique.FiniteScore
