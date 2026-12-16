module

public import UniversalClique.SplitReplicaCost
public import Mathlib.Logic.Equiv.Fintype

/-!
# Aligning the replica laws across a random choice of physical indices

Fix one injection as the common list of replica addresses. In each
sample, a permutation transports these addresses to the sampled keys.
The latent variable retains the injection along with the public value
and message. All three laws decompose as uniform averages of the
corresponding physical laws, including tests of the sampled injection.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore

variable {n d k D : ℕ} {X : Type}

def align (b s : Sample n d k) : Equiv.Perm (Fin k) :=
  (Equiv.Perm.exists_extending_pair b s b.injective s.injective).choose

theorem align_apply (b s : Sample n d k) (i : Role n d) : align b s (b i) = s i :=
  (Equiv.Perm.exists_extending_pair b s b.injective s.injective).choose_spec i

abbrev MixSpace (n d k D : ℕ) (X : Type) :=
  Replica.Space (Fin k) (Sample n d k × X × X) X D

def toPhysical (b : Sample n d k) (y : MixSpace n d k D X) : SplitSpace k D X :=
  (y.1.2,fun i => y.2 ((align b y.1.1).symm i))

def mixLatent (v : FiniteSetup k X) (T : Finset (Role n d)) (w : Sample n d k × X × X) :=
  (Fintype.card (Sample n d k) : ℝ)⁻¹ * v.repLatent (T.map w.1) w.2

def mixKeys (p : X → Fin k → X → ℝ) (b : Sample n d k)
    (w : Sample n d k × X × X) (i : Fin k) := p w.2.1 (align b w.1 i)

variable (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (b : Sample n d k)
  (T B : Finset (Role n d))

def mixProduct (D : ℕ) : MixSpace n d k D X → ℝ :=
  Replica.product (v.mixLatent T) (mixKeys p b)

theorem mixLatent_nn (w) : 0 ≤ v.mixLatent T w :=
  mul_nonneg (by positivity) (v.repLatent_nn _ _)

theorem mixProduct_eq (D : ℕ) (y : MixSpace n d k D X) :
    v.mixProduct p b T D y = (Fintype.card (Sample n d k) : ℝ)⁻¹ *
      v.repProduct p (T.map y.1.1) D (toPhysical b y) := by
  rw [mixProduct,Replica.product,mixLatent,mul_assoc,repProduct,Replica.product]
  apply congrArg ((Fintype.card (Sample n d k) : ℝ)⁻¹ * ·)
  apply congrArg (v.repLatent (T.map y.1.1) y.1.2 * ·)
  refine Fintype.prod_equiv (align b y.1.1) _ _ ?_
  intro i
  simp only [mixKeys,toPhysical,Equiv.symm_apply_apply]

private def mixEquiv (D : ℕ) (X : Type) :
    MixSpace n d k D X ≃ Sample n d k × SplitSpace k D X where
  toFun y := (y.1.1,toPhysical b y)
  invFun z := ((z.1,z.2.1),fun i => z.2.2 (align b z.1 i))
  left_inv y := by simp [toPhysical]
  right_inv z := by simp [toPhysical]

variable [Fintype X]

def mixNative (D : ℕ) (y : MixSpace n d k D X) : ℝ :=
  (Fintype.card (Sample n d k) : ℝ)⁻¹ *
    v.repNative p (T.map y.1.1) (B.map y.1.1) D (toPhysical b y)

def mixSplit (D : ℕ) (y : MixSpace n d k D X) : ℝ :=
  (Fintype.card (Sample n d k) : ℝ)⁻¹ *
    v.repSplit p (T.map y.1.1) (B.map y.1.1) D (toPhysical b y)

theorem mixLatent_sum [Nonempty (Sample n d k)] : ∑ w, v.mixLatent T w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mixLatent,← mul_sum,v.repLatent_sum,mul_one,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

variable (D : ℕ) (H : Sample n d k → SplitSpace k D X → ℝ)

private theorem mix_test (q : Sample n d k → SplitSpace k D X → ℝ) :
    (∑ y : MixSpace n d k D X, (Fintype.card (Sample n d k) : ℝ)⁻¹ *
      q y.1.1 (toPhysical b y) * H y.1.1 (toPhysical b y)) =
      ∑ s, (Fintype.card (Sample n d k) : ℝ)⁻¹ * ∑ z, q s z * H s z := by
  simp only [mul_sum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (mixEquiv b D X) _ _ ?_
  intro y
  exact mul_assoc _ _ _

theorem mixProduct_test :
    (∑ y, v.mixProduct p b T D y * H y.1.1 (toPhysical b y)) =
      ∑ s, (Fintype.card (Sample n d k) : ℝ)⁻¹ *
        ∑ z, v.repProduct p (T.map s) D z * H s z := by
  simp only [v.mixProduct_eq]
  exact mix_test b D H (fun s => v.repProduct p (T.map s) D)

theorem mixNative_test :
    (∑ y, v.mixNative p b T B D y * H y.1.1 (toPhysical b y)) =
      ∑ s, (Fintype.card (Sample n d k) : ℝ)⁻¹ *
        ∑ z, v.repNative p (T.map s) (B.map s) D z * H s z :=
  mix_test b D H (fun s => v.repNative p (T.map s) (B.map s) D)

theorem mixSplit_test :
    (∑ y, v.mixSplit p b T B D y * H y.1.1 (toPhysical b y)) =
      ∑ s, (Fintype.card (Sample n d k) : ℝ)⁻¹ *
        ∑ z, v.repSplit p (T.map s) (B.map s) D z * H s z :=
  mix_test b D H (fun s => v.repSplit p (T.map s) (B.map s) D)

end UniversalClique.FiniteSetup
