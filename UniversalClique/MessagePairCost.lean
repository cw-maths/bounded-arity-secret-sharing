module

public import UniversalClique.KeyCost
public import UniversalClique.FiniteSetup

/-!
# Reading the bit and message together

Include the secret in the message observation. This can add at most
one bit to the conditional information cost of the target keys even
without any privacy hypothesis.
-/

@[expose] public section

namespace UniversalClique.FiniteSetup

open BoundedArity
open scoped ENNReal

theorem cmi_pair_le {Ω X Y Z S : Type} (μ : PMF Ω) (x : Ω → X) (y : Ω → Y)
    (z : Ω → Z) (s : Ω → S) (hμ : pmfEntropy μ ≠ ⊤) :
    cmi μ x (fun w => (s w, y w)) z ≤ cmi μ x y z + pmfEntropyReal (μ.map s) := by
  have hs := pmfEntropy_map_ne_top μ s hμ
  have hy := pmfEntropy_map_ne_top μ (fun w => (y w, z w)) hμ
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,hy⟩)
    (joint_subadditive μ s (fun w => (y w, z w)))
  rw [ENNReal.toReal_add hs hy] at h
  have h₁ : pmfEntropyReal (μ.map (fun w => ((s w,y w),z w))) =
      pmfEntropyReal (μ.map (fun w => (s w,y w,z w))) := by
    apply entropy_of_same_fibers μ hμ
    intro a b
    simp only [Prod.mk.injEq, and_assoc]
  have h₂ : pmfEntropyReal (μ.map (fun w => (x w,y w,z w))) ≤
      pmfEntropyReal (μ.map (fun w => (x w,(s w,y w),z w))) := by
    apply entropy_of_factor μ hμ
    intro a b
    simp only [Prod.mk.injEq]
    tauto
  unfold cmi
  rw [h₁]
  change pmfEntropyReal (μ.map (fun w => (s w, y w, z w))) ≤
    pmfEntropyReal (μ.map s) + pmfEntropyReal (μ.map (fun w => (y w, z w))) at h
  linarith only [h,h₂]

theorem joint_bit_bound {k : ℕ} {X : Type} [Fintype X] (u : FiniteSetup k X) {C : ℝ}
    (hw : u.setup.Within C) {T : Finset (Fin k)} (ht : 2 ≤ T.card)
    (B : Finset (Fin k)) (hb : Disjoint T B) :
    cmi u.law (fun w => fun i : T => w.2.2.1 i.val)
      (fun w => (w.1,w.2.2.2 T)) (fun w => (w.2.1, fun i : B => w.2.2.1 i.val)) ≤
      C * T.card + 1 :=
  (cmi_pair_le u.setup.μ (u.setup.toDeal.view T) (u.setup.msg T)
    (u.setup.givenKeys B) u.setup.secret u.setup.entropyFinite).trans
      (add_le_add (u.setup.joint_message_bound hw ht T B hb) u.setup.toDeal.fair_entropy.le)

end UniversalClique.FiniteSetup
