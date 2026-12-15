module

public import UniversalClique.FibreKernel

/-!
# Forgetting part of a retained observation

Each signed residual on a coarse fibre is the total of its finer
residuals. Consequently, replacing the retained data by anything read
from them preserves the error bound for the same output kernel.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω A H U V : Type} [Fintype Ω] [Fintype A] [Fintype U] [Fintype V]

theorem fibre_l1_forget (r : Ω → ℝ) (u : Ω → U) (v : Ω → V) (hr : Reads u v) :
    (∑ b, |marginal r v b|) ≤ ∑ b, |marginal r u b| := by
  apply fibre_l1
  intro g hg hb
  let t (b : U) := if h : ∃ z, u z = b then g h.choose else 0
  have ht (z : Ω) : t (u z) = g z := by
    have he : ∃ w, u w = u z := ⟨z,rfl⟩
    unfold t
    rw [dite_eq_left he]
    exact hg _ _ (hr _ _ he.choose_spec)
  have hu (b : U) : |t b| ≤ 1 := by
    unfold t
    split
    · exact hb _
    simp
  have h := marginal_sum r u t
  simp only [ht] at h
  rw [← h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu b)

omit [Fintype U] [Fintype A] in
private theorem signed_residual (p : Ω → ℝ) (x : Ω → A) (h : Ω → H)
    (u : Ω → U) (a : A) (b : U) :
    marginal p (fun z => (x z,u z)) (a,b) - marginal (fun z => p z * kernel p x h z a) u b =
      marginal (fun z => p z * (atom x a z - kernel p x h z a)) u b := by
  rw [marginal,marginal,← sum_sub_distrib,marginal]
  refine sum_congr rfl fun z _ => ?_
  by_cases hu : u z = b <;> by_cases hx : x z = a <;> simp [hu,hx,atom,mul_sub]

theorem forget_tv (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (u : Ω → U) (v : Ω → V)
    (hr : Reads u v) (ε : ℝ)
    (ht : tv (marginal p (fun z => (x z,u z)))
      (fun w => marginal (fun z => p z * kernel p x h z w.1) u w.2) ≤ ε) :
    tv (marginal p (fun z => (x z,v z)))
      (fun w => marginal (fun z => p z * kernel p x h z w.1) v w.2) ≤ ε := by
  refine le_trans ?_ ht
  simp only [tv,Fintype.sum_prod_type,signed_residual]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (by norm_num)
  exact fibre_l1_forget _ u v hr

end UniversalClique.FiniteScore
