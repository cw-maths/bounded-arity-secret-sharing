module

public import UniversalClique.AtomKernel
public import UniversalClique.MergeUpper

/-!
# From residual correlations to a conditional kernel in total variation

Testing against the sign of each projected residual gives its full
absolute mass over the conditioning variable. The bound scales with
the number of output atoms and is uniform in the size of the observed
conditioning alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω A H Y : Type*} [Fintype Ω] [Fintype A] [Fintype Y]

/-- Duality on the finite alphabet of the observation. -/
theorem fibre_l1 (r : Ω → ℝ) (y : Ω → Y) (ε : ℝ)
    (hε : ∀ g : Ω → ℝ, Reads y g → (∀ z, |g z| ≤ 1) → |∑ z, r z * g z| ≤ ε) :
    ∑ b, |marginal r y b| ≤ ε := by
  let s := fun b => if 0 ≤ marginal r y b then (1 : ℝ) else -1
  have hs (b : Y) : |s b| ≤ 1 := by unfold s; split <;> simp
  have hm (b : Y) : |marginal r y b| = marginal r y b * s b := by
    unfold s
    split
    · next he => simp [abs_of_nonneg he]
    · next he => simp [abs_of_neg (lt_of_not_ge he)]
  simp_rw [hm]
  rw [marginal_sum]
  exact (le_abs_self _).trans (hε (s ∘ y) (fun _ _ e => congrArg s e) (fun z => hs _))

/-- Replace the output by its kernel given a smaller observation while
retaining the other observations. The test bound can be proved by a
replica swap moving the larger test into the next refinement. -/
theorem kernel_tv (p : Ω → ℝ) (x : Ω → A) (h : Ω → H) (y : Ω → Y) (ε : ℝ)
    (hε : ∀ a, ∀ g : Ω → ℝ, Reads y g → (∀ z, |g z| ≤ 1) →
      |∑ z, p z * ((atom x a z - kernel p x h z a) * g z)| ≤ ε) :
    MergeUpper.tv (marginal p (fun z => (x z,y z)))
      (fun w => ∑ z, if y z = w.2 then p z * kernel p x h z w.1 else 0) ≤
        (Fintype.card A : ℝ) * ε / 2 := by
  rw [MergeUpper.tv, Fintype.sum_prod_type]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  let r := fun z => p z * (atom x a z - kernel p x h z a)
  have he (b : Y) : marginal p (fun z => (x z,y z)) (a,b) -
      (∑ z, if y z = b then p z * kernel p x h z a else 0) = marginal r y b := by
    rw [marginal, ← sum_sub_distrib, marginal]
    refine sum_congr rfl fun z _ => ?_
    by_cases hy : y z = b <;> by_cases hx : x z = a <;> simp [hy,hx,r,atom,mul_sub]
  refine (sum_congr rfl fun b _ => congrArg abs (he b)).le.trans ?_
  apply fibre_l1
  intro g hg hb
  simpa only [r, mul_assoc] using hε a g hg hb

end UniversalClique.FiniteScore
