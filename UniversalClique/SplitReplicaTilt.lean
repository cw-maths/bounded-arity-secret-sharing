module

public import UniversalClique.SplitReplica
public import UniversalClique.SplitProduct
public import UniversalClique.NativeProbeLaw

/-!
# Realizing the split comparison by two changes of replica measure

The native likelihood on targets and outsiders corrects the product of
zero copies to the true joint key marginal. Then the outside message
density gives the split comparison. Both changes retain the entire
array of independent positive copies, even for the physical indices
absent from the triple.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (T B : Finset (Fin k)) (D : ℕ)

def repNative (y : SplitSpace k D X) : ℝ :=
  v.repProduct p T D y * v.splitLikelihood p T B ((repTriple T B y).1,(repTriple T B y).2.2)

def repSplit (y : SplitSpace k D X) : ℝ :=
  v.repNative p T B D y * v.msgRatio T B (repTriple T B y).2

theorem repProduct_joint_test (g : Triple T B X → (Fin D → Fin k → X) → ℝ) :
    (∑ y, v.repProduct p T D y * g (repTriple T B y) (repProbes y)) =
      ∑ a, v.tripleProduct p T B a *
        ∑ u, (∏ d, ∏ i, p a.2.2.1 i (u d i)) * g a u := by
  rw [v.tripleProduct_test]
  exact v.repProduct_test p T D (fun z m =>
    g ((splitKeys T B z).1,m,(splitKeys T B z).2))

theorem repProduct_joint :
    marginal (v.repProduct p T D) (fun y => (repTriple T B y,repProbes y)) =
      fun z => v.tripleProduct p T B z.1 * ∏ d, ∏ i, p z.1.2.2.1 i (z.2 d i) := by
  funext z
  rcases z with ⟨a,u⟩
  have h := v.repProduct_joint_test p T B D (fun b r => if (b,r) = (a,u) then 1 else 0)
  simpa [marginal,ite_and,mul_ite] using h

theorem repProduct_triple (hp : v.Marginals p) :
    marginal (v.repProduct p T D) (repTriple T B) = v.tripleProduct p T B := by
  funext a
  have h := v.repProduct_joint_test p T B D (fun b _ => if b = a then 1 else 0)
  have hn (x : X) : ∑ u : Fin D → Fin k → X, (∏ d, ∏ i, p x i (u d i)) = 1 :=
    ArmProduct.prod_sum (p := fun b (_ : Fin D) (r : Fin k → X) => ∏ i, p b i (r i))
      (fun b _ => ArmProduct.prod_sum hp.norm b) x
  simp only [← sum_mul,hn,one_mul] at h
  simp [mul_ite] at h
  rw [← h]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : repTriple T B y = a <;> simp [he]

private theorem marginal_mul {Ω A : Type} [Fintype Ω] (q : Ω → ℝ)
    (f : Ω → A) (r : A → ℝ) :
    marginal (fun y => q y * r (f y)) f = fun a => marginal q f a * r a := by
  funext a
  rw [marginal,marginal,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f y = a <;> simp [h]

theorem repNative_triple (hp : v.Marginals p) :
    marginal (v.repNative p T B D) (repTriple T B) = v.messageProduct T B := by
  have h := marginal_mul (v.repProduct p T D) (repTriple T B)
    (fun a => v.splitLikelihood p T B (a.1,a.2.2))
  rw [v.repProduct_triple p T B D hp] at h
  exact h.trans (funext fun a => (v.messageProduct_factor p T B hp a).symm)

theorem repSplit_triple (hp : v.Marginals p) :
    marginal (v.repSplit p T B D) (repTriple T B) = v.comparison T B := by
  have h := marginal_mul (v.repNative p T B D) (repTriple T B) (fun a => v.msgRatio T B a.2)
  rw [v.repNative_triple p T B D hp] at h
  exact h.trans (funext fun a => (v.comparison_ratio T B a).symm)

theorem repNative_joint (hp : v.Marginals p) :
    marginal (v.repNative p T B D) (fun y => (repTriple T B y,repProbes y)) =
      fun z => v.messageProduct T B z.1 * ∏ d, ∏ i, p z.1.2.2.1 i (z.2 d i) := by
  have h := marginal_mul (v.repProduct p T D) (fun y => (repTriple T B y,repProbes y))
    (fun z => v.splitLikelihood p T B (z.1.1,z.1.2.2))
  rw [v.repProduct_joint] at h
  refine h.trans (funext fun z => ?_)
  rw [v.messageProduct_factor p T B hp,mul_right_comm]

theorem repSplit_joint (hp : v.Marginals p) :
    marginal (v.repSplit p T B D) (fun y => (repTriple T B y,repProbes y)) =
      fun z => v.comparison T B z.1 * ∏ d, ∏ i, p z.1.2.2.1 i (z.2 d i) := by
  have h := marginal_mul (v.repNative p T B D) (fun y => (repTriple T B y,repProbes y))
    (fun z => v.msgRatio T B z.1.2)
  rw [v.repNative_joint p T B D hp] at h
  refine h.trans (funext fun z => ?_)
  rw [v.comparison_ratio,mul_right_comm]

theorem repSplit_extend (t : ℕ) (hp : v.Marginals p) :
    marginal (v.repSplit p T B (t+1)) (fun y => (repTriple T B y,repProbes y)) =
      marginal (push (v.extend p t T B) (v.comparison T B))
        (fun y => (recoverTriple T B y,y.1.2)) := by
  rw [v.repSplit_joint p T B _ hp,v.extend_project p t T B hp (v.comparison T B)
    (split_nn _ (v.original_nn T B)) (v.ref_portion p t T B hp)]
  rfl

end UniversalClique.FiniteSetup
