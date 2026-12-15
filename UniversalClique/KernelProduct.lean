module

public import UniversalClique.KernelHybrid
public import UniversalClique.FibreKernel

/-!
# The conditional product of the output kernels

Each coordinate is predicted from a local observation. Holding fixed a
joint assignment of the outputs, telescope over the coordinates and
then test against the sign on the common base. Summing over assignments
costs only the output alphabet size, independently of the size of the
common base or local observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω I A H Y B : Type} [Fintype Ω] [Fintype I] [Fintype A] [Fintype B]

omit [Fintype Ω] [Fintype A] in
private theorem joint_atom (x : I → Ω → A) (a : I → A) (z : Ω) :
    (∏ i, atom (x i) (a i) z) = if (fun i => x i z) = a then 1 else 0 := by
  split
  · next he => simp [atom, ← he]
  · next he =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ i) (by simp [atom,hi])

theorem product_tv
    (p : Ω → ℝ) (x : I → Ω → A) (h : I → Ω → H)
    (y : I → Ω → Y) (base : Ω → B) (ε : I → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hr : ∀ i, Reads (y i) base ∧ ∀ j, i ≠ j → Reads (y i) (x j) ∧ Reads (y i) (h j))
    (herr : ∀ i a, ∀ f : Ω → ℝ, Reads (y i) f → (∀ z, |f z| ≤ 1) →
      |∑ z, p z * ((atom (x i) a z - kernel p (x i) (h i) z a) * f z)| ≤ ε i) :
    MergeUpper.tv (marginal p (fun z => ((fun i => x i z),base z)))
      (fun w => ∑ z, if base z = w.2 then p z * ∏ i, kernel p (x i) (h i) z (w.1 i) else 0) ≤
        (Fintype.card (I → A) : ℝ) * (∑ i, ε i) / 2 := by
  rw [MergeUpper.tv, Fintype.sum_prod_type]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  let X := fun i => atom (x i) (a i)
  let K := fun i z => kernel p (x i) (h i) z (a i)
  let r := fun z => p z * ((∏ i, X i z) - ∏ i, K i z)
  have he (u : B) : marginal p (fun z => ((fun i => x i z),base z)) (a,u) -
      (∑ z, if base z = u then p z * ∏ i, K i z else 0) = marginal r base u := by
    rw [marginal, ← sum_sub_distrib, marginal]
    refine sum_congr rfl fun z _ => ?_
    unfold r X
    rw [joint_atom]
    by_cases hu : base z = u <;> by_cases hx : (fun i => x i z) = a <;>
      simp [hu,hx,mul_sub]
  refine (sum_congr rfl fun u _ => congrArg abs (he u)).le.trans ?_
  apply fibre_l1
  intro g hg hb
  have ht : (∑ z, r z * g z) = (∑ z, p z * (g z * ∏ i, X i z)) -
      ∑ z, p z * (g z * ∏ i, K i z) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold r
    ring
  rw [ht]
  refine hybrid_reads p g X K univ ε y hb ?_ ?_ ?_ (fun i _ => herr i (a i))
  · intro i _ z
    exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (atom_bounds (x i) (a i) z).1,
      (atom_bounds (x i) (a i) z).2⟩
  · intro i _ z
    have hh := kernel_bound p (x i) (h i) hp z (a i)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  intro i _
  refine ⟨fun z w e => hg z w ((hr i).1 z w e),?_⟩
  intro j _ hne
  obtain ⟨hx,hh⟩ := (hr i).2 j hne
  refine ⟨?_, fun z w e => reads_pred _ _ _ z w (hh z w e)⟩
  intro z w e
  simp [X, atom, hx z w e]

end UniversalClique.FiniteScore
