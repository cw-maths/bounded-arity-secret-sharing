module

public import UniversalClique.SplitRatio
public import UniversalClique.SampledExperiment
public import UniversalClique.ReplicaSeparate

/-!
# Product replicas of the public value, message and physical keys

Use the actual joint public and message law as the latent distribution.
At each physical index, the zero copy and all additional copies have
the key's marginal given the public value. A likelihood change on the
outside keys and message is fixed by swaps of target copies.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy
open scoped Classical

abbrev SplitSpace (k D : ℕ) (X : Type) := Replica.Space (Fin k) (X × X) X D

variable {k D : ℕ} {X : Type}

section

variable (T B : Finset (Fin k))

def repTriple (y : SplitSpace k D X) : Triple T B X :=
  ((fun i => y.2 i.val none),y.1.2,y.1.1,(fun i => y.2 i.val none))

def repProbes (y : SplitSpace k D X) : Fin D → Fin k → X :=
  fun d i => y.2 i (some d)

theorem repTriple_visible (D : ℕ) :
    Replica.VisibleInput B 0 (fun y : SplitSpace k D X => (repTriple T B y).2) := by
  intro y z he
  let a : Replica.Address (Fin k) D := fun i => if i ∈ B then some none else none
  have ho : Replica.Old 0 a := by
    intro i j hij
    by_cases h : i ∈ B <;> simp [a,h] at hij
  have hz : Replica.zeros a ⊆ B := by
    intro i hi
    by_contra hn
    simp [a,hn] at hi
  have eq := (Replica.display_eq _).mp he false a ⟨ho,hz⟩
  have hw := congrArg Prod.fst eq
  change y.1 = z.1 at hw
  change (y.1.2,y.1.1,fun i : B => y.2 i.val none) = (z.1.2,z.1.1,fun i : B => z.2 i.val none)
  have hm := congrArg Prod.snd hw
  have hp := congrArg Prod.fst hw
  refine Prod.ext hm (Prod.ext hp ?_)
  funext i
  have h : (a i.val).map (y.2 i.val) = (a i.val).map (z.2 i.val) :=
    congrFun (congrArg Prod.snd eq) i.val
  simpa [a,i.property] using h

end

variable (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (T : Finset (Fin k))

def repLatent (w : X × X) :=
  weights (v.law.map (fun z => (message T z,z.2.1))) (w.2,w.1)

def repProduct (D : ℕ) : SplitSpace k D X → ℝ :=
  Replica.product (v.repLatent T) (fun w => p w.1)

theorem repLatent_nn : ∀ w, 0 ≤ v.repLatent T w := fun _ => weights_nn _ _

variable [Fintype X]

theorem repLatent_sum : ∑ w, v.repLatent T w = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simpa only [Fintype.sum_prod_type,repLatent] using
    weights_sum (v.law.map (fun z => (message T z,z.2.1)))

theorem repLatent_eq (z m : X) :
    v.repLatent T (z,m) = weights (v.keyLaw.map Prod.fst) z * v.messageKernel T z m := by
  let q := weights (v.law.map (fun w => (message T w,w.2.1)))
  have hz : weights (v.keyLaw.map Prod.fst) = weights (v.law.map (fun w => w.2.1)) := by
    rw [keyLaw,PMF.map_comp]
    rfl
  have hm : weights (v.keyLaw.map Prod.fst) = marginal q Prod.snd := by
    unfold q
    rw [hz,weights_map,PMF.map_comp]
    rfl
  rw [messageKernel,← hz,hm]
  rcases (show 0 ≤ q (m,z) from weights_nn _ _).eq_or_lt with h|h
  · change q (m,z) = _ * (q (m,z) / _)
    simp only [← h,zero_div,mul_zero]
  exact (mul_div_cancel₀ (q (m,z)) (marginal_pos (weights_nn _) h Prod.snd).ne').symm

private def repEquiv (k D : ℕ) (X : Type) :
    SplitSpace k D X ≃ (X × (Fin k → X)) × X × (Fin D → Fin k → X) where
  toFun y := ((y.1.1,fun i => y.2 i none),y.1.2,repProbes y)
  invFun w := ((w.1.1,w.2.1), fun i c => match c with
    | none => w.1.2 i
    | some j => w.2.2 j i)
  left_inv y := by
    refine Prod.ext rfl ?_
    funext i c
    cases c <;> rfl
  right_inv _ := rfl

theorem repProduct_test (D : ℕ)
    (g : (X × (Fin k → X)) → X → (Fin D → Fin k → X) → ℝ) :
    ∑ y, v.repProduct p T D y * g (y.1.1,fun i => y.2 i none) y.1.2 (repProbes y) =
      ∑ z, v.reference p z * ∑ m, v.messageKernel T z.1 m *
        ∑ u, (∏ d, ∏ i, p z.1 i (u d i)) * g z m u := by
  simp only [mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (repEquiv k D X) _ _ ?_
  intro y
  change v.repProduct p T D y * _ = v.reference p (y.1.1,fun i => y.2 i none) *
    (v.messageKernel T y.1.1 y.1.2 * ((∏ d, ∏ i, p y.1.1 i (y.2 i (some d))) *
      g (y.1.1,fun i => y.2 i none) y.1.2 (repProbes y)))
  simp only [repProduct,Replica.product,Fintype.prod_option,prod_mul_distrib,
    reference,FiniteScore.product]
  rw [show v.repLatent T y.1 = _ from v.repLatent_eq T y.1.1 y.1.2]
  rw [prod_comm (f := fun i d => p y.1.1 i (y.2 i (some d)))]
  ring

end UniversalClique.FiniteSetup
