module

public import UniversalClique.AtomKernel
public import UniversalClique.MergeUpper

/-!
# Coarsening the conditioning data of an output kernel

The prediction energy gain across two refinements bounds the cost of
replacing an intermediate kernel by the coarse kernel. The discrepancy
can be tested jointly with an arbitrary retained finite observation.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω H K L U A : Type} [Fintype Ω] [Fintype U] [Fintype A]

private theorem contract (q r : Ω → ℝ) (u : Ω → U) :
    (∑ b, |marginal q u b - marginal r u b|) ≤ ∑ z, |q z - r z| := by
  calc
    _ ≤ ∑ b, ∑ z, |(if u z = b then q z else 0) - (if u z = b then r z else 0)| := by
      refine sum_le_sum fun b _ => ?_
      rw [marginal,marginal,← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (u z)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      simp

/-- The error for each output atom is at most the square root of the
energy gain. The retained observation need not determine the kernel. -/
theorem coarsen_tv (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (k : Ω → K) (l : Ω → L)
    (u : Ω → U) (δ ε : ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hk : Reads k h) (hl : Reads l k)
    (hen : ∀ a, Real.sqrt (energy p (atom x a) l - energy p (atom x a) h) ≤ δ)
    (ht : tv (marginal p (fun z => (x z,u z)))
      (fun w => marginal (fun z => p z * kernel p x k z w.1) u w.2) ≤ ε) :
    tv (marginal p (fun z => (x z,u z)))
      (fun w => marginal (fun z => p z * kernel p x h z w.1) u w.2) ≤
        ε + (Fintype.card A : ℝ) * δ / 2 := by
  have triangle (a b c : A × U → ℝ) : tv a c ≤ tv a b + tv b c := by
    rw [tv,tv,tv,← add_div,← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => abs_sub_le _ _ _) (by norm_num)
  refine (triangle _ _ _).trans (add_le_add ht ?_)
  rw [tv,Fintype.sum_prod_type]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun a _ => ?_
  refine (contract (fun z => p z * kernel p x k z a)
    (fun z => p z * kernel p x h z a) u).trans ?_
  have hkl : energy p (atom x a) k ≤ energy p (atom x a) l := by
    rw [← sub_nonneg, ← step p _ k l hp hl]
    exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
  refine le_trans ?_ ((Real.sqrt_le_sqrt (sub_le_sub hkl (le_refl _))).trans (hen a))
  simp only [← mul_sub,abs_mul,abs_of_nonneg (hp _),kernel]
  apply Real.le_sqrt_of_sq_le
  refine (Overlap.square_mean_le p (fun z => |pred p (atom x a) k z - pred p (atom x a) h z|)
    hp hp1).trans_eq ?_
  simpa only [sq_abs] using step p (atom x a) h k hp hk

end UniversalClique.FiniteScore
