module

public import UniversalClique.NativeDecoderProbesJoint
public import UniversalClique.SplitReplicaTilt

/-!
# All decoder and native observations on the tilted replica law

Each ordinary or synthetic key may independently reorder its probes.
Consequently the row reserved for synthetic keys by the native table
does not cost a decoder probe at any ordinary key.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy FiniteSetup
open scoped Classical

abbrev RowOrder (k t : ℕ) := Fin k → Equiv.Perm (Fin (t+1))

variable {k n d D R b c : ℕ} {P E X Z : Type}

def reorder {t : ℕ} (π : RowOrder k t) : Equiv.Perm (Probes k t X) where
  toFun w := fun i j => w (π j i) j
  invFun w := fun i j => w ((π j).symm i) j
  left_inv w := by funext i j; simp
  right_inv w := by funext i j; simp

theorem reorder_mass {t : ℕ} (π : RowOrder k t) (p : X → Fin k → X → ℝ) (x : X)
    (w : Probes k t X) : probeMass p x (reorder π w) = probeMass p x w := by
  rw [probeMass,probeMass,prod_comm]
  conv => rhs; rw [prod_comm]
  refine prod_congr rfl fun j _ => Fintype.prod_equiv (π j) _ _ ?_
  exact fun _ => rfl

variable [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
  (t : ℕ) (hp : v.Marginals p)

include hp in
theorem repSplit_reordered (T B : Finset (Fin k)) (π : RowOrder k t)
    (F : Triple T B X → Probes k t X → ℝ) :
    (∑ z, v.repSplit p T B (t+1) z * F (repTriple T B z) (reorder π (repProbes z))) =
      ∑ a, v.comparison T B a * ∑ w, probeMass p a.2.2.1 w * F a w := by
  have hm := marginal_sum (v.repSplit p T B (t+1))
    (fun z => (repTriple T B z,repProbes z)) (fun a => F a.1 (reorder π a.2))
  rw [v.repSplit_joint p T B _ hp,Fintype.sum_prod_type] at hm
  refine hm.symm.trans (sum_congr rfl fun a _ => ?_)
  rw [mul_sum]
  refine Fintype.sum_equiv (reorder π) _ _ fun w => ?_
  rw [reorder_mass,mul_assoc]
  rfl

variable [Inhabited Z] (r : ℝ → Z)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)
  (g : DecoderFamily n k R P E X) (h : Fin b → Fin t) (u : Fin c → Fin t)

def replicaJoint (q : Selection P E k R) (π : RowOrder k t) (z : SplitSpace k (t+1) X) :=
  jointOnInputs v p t r hd f l g h u q (repTriple (selected f q) (outsiders hd f l q) z)
    (reorder π (repProbes z))

variable [Fintype P] [Fintype E]
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hf : Placed d f)

/-- Every joint test of all native and decoder observations on the
split channel has exactly its expectation under the two tilted factors
on product replicas, averaged over the same pair of injections. -/
theorem channel_ref_replica (π : Selection P E k R → RowOrder k t)
    (F : JointObservation n d D b c (KeyMark E t Z) → ℝ) :
    let a := channel v p t hp hP hk hd f hf l
    (∑ y, a.refLaw v y * F (decoderJoint v p t r hd f l g h u y)) =
      ∑ q, a.w q * ∑ z, v.repSplit p (selected f q) (outsiders hd f l q) (t+1) z *
        F (replicaJoint v p t r hd f l g h u q (π q) z) := by
  intro a
  refine (channel_ref_joint v p t r hd f l g h u hp hP hk hf F).trans ?_
  exact sum_congr rfl fun q _ => congrArg (a.w q * ·)
    (repSplit_reordered v p t hp (selected f q) (outsiders hd f l q) (π q)
      (fun b w => F (jointOnInputs v p t r hd f l g h u q b w))).symm

end UniversalClique.Native
