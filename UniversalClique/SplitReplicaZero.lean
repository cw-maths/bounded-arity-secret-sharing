module

public import UniversalClique.SplitReplica

/-!
# Choosing one copy of every physical key

After forgetting the message, the zero copies in the product experiment
have the same law as the independent-key reference. One may replace
any subset of these copies by a common row of positive probes.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {k D : ℕ} {X : Type}

def repZero (z : SplitSpace k D X) : X × (Fin k → X) :=
  (z.1.1,fun i => z.2 i none)

def repChosen (S : Finset (Fin k)) (b : Fin D) (z : SplitSpace k D X) : X × (Fin k → X) :=
  (z.1.1,fun i => z.2 i (if i ∈ S then none else some b))

variable [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (T : Finset (Fin k))

theorem repProduct_zero (D : ℕ) (hp : v.Marginals p) :
    marginal (v.repProduct p T D) repZero = v.reference p := by
  have hn (x : X) : ∑ u : Fin D → Fin k → X, (∏ d, ∏ i, p x i (u d i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin D => Fin k → X)
      (fun _ u => ∏ i, p x i (u i))]
    simp only [← Fintype.prod_sum (κ := fun _ : Fin k => X) (p x),hp.norm,prod_const_one]
  have he (g : X × (Fin k → X) → ℝ) :
      (∑ z, v.repProduct p T D z * g (repZero z)) = ∑ x, v.reference p x * g x := by
    refine (v.repProduct_test p T D (fun x _ _ => g x)).trans ?_
    simp only [← sum_mul,hn,one_mul]
    refine sum_congr rfl fun x _ => ?_
    have hpub : weights (v.keyLaw.map Prod.fst) x.1 = weights (v.law.map (fun w => w.2.1)) x.1 := by
      rw [keyLaw,PMF.map_comp]
      rfl
    rcases (weights_nn (v.keyLaw.map Prod.fst) x.1).eq_or_lt with h|h
    · simp only [reference,product,← h,zero_mul]
    rw [v.messageKernel_sum T _ (h.trans_eq hpub),one_mul]
  funext w
  have h := he (fun x => if x = w then 1 else 0)
  simp [mul_ite] at h
  rw [← h]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : repZero y = w <;> simp [e]

theorem repProduct_chosen (S : Finset (Fin k)) (b : Fin D) (hp : v.Marginals p) :
    marginal (v.repProduct p T D) (repChosen S b) = v.reference p := by
  obtain ⟨σ,hpσ,hm⟩ := Replica.product_swap (v.repLatent T) (fun w => p w.1)
    (fun _ w u => (w,u)) S b
  have he (y : SplitSpace k D X) : repZero (σ y) = repChosen S b y := by
    have h := hm false (fun _ => some none) y
    have hw := congrArg Prod.fst h
    have hx := congrArg Prod.snd h
    change (σ y).1 = y.1 at hw
    have hz := congrArg Prod.fst hw
    refine Prod.ext hz (funext fun i => ?_)
    have hi := congrFun hx i
    by_cases hs : i ∈ S <;> simpa [repZero,repChosen,Replica.read,Replica.move,hs] using hi
  rw [← v.repProduct_zero p T D hp]
  funext w
  refine Fintype.sum_equiv σ _ _ ?_
  intro y
  have h : v.repProduct p T D (σ y) = v.repProduct p T D y := hpσ y
  rw [he,h]

end UniversalClique.FiniteSetup
