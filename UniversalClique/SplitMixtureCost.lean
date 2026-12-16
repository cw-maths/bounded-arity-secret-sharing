module

public import UniversalClique.SplitMixture
public import UniversalClique.SplitReplicaCost
public import UniversalClique.SplitProductCost

/-!
# Costs of the native and message tilts with a random assignment

The latent variable retains the sampled injection. Both changes
of measure preserve its uniform law, so their costs are averages of
the costs at fixed assignments. The second factor reads the outside
zero copies at fixed roles, even though their physical indices vary.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {n d k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (b : Sample n d k) (T B : Finset (Role n d)) (D : ℕ)

def mixLikelihood (y : MixSpace n d k D X) : ℝ :=
  let z := repTriple (T.map y.1.1) (B.map y.1.1) (toPhysical b y)
  v.splitLikelihood p (T.map y.1.1) (B.map y.1.1) (z.1,z.2.2)

def mixRatio (y : MixSpace n d k D X) : ℝ :=
  let z := repTriple (T.map y.1.1) (B.map y.1.1) (toPhysical b y)
  v.msgRatio (T.map y.1.1) (B.map y.1.1) z.2

theorem mixLikelihood_nn (hp : v.Marginals p) (y : MixSpace n d k D X) :
    0 ≤ v.mixLikelihood p b T B D y :=
  v.splitLikelihood_nn p (T.map y.1.1) (B.map y.1.1) hp _

theorem mixRatio_nn (y : MixSpace n d k D X) : 0 ≤ v.mixRatio b T B D y :=
  v.msgRatio_nn (T.map y.1.1) (B.map y.1.1) _

theorem mixRatio_visible : Replica.VisibleInput (B.map b) 0 (v.mixRatio b T B D) := by
  rintro ⟨⟨s,w⟩,r⟩ ⟨⟨t,u⟩,l⟩ he
  let a : Replica.Address (Fin k) D := fun i => if i ∈ B.map b then some none else none
  have ho : Replica.Old 0 a := by
    intro i j hij
    unfold a at hij
    split at hij <;> cases hij
  have hz : Replica.zeros a ⊆ B.map b := by
    intro i hi
    by_contra hn
    have heq := (Replica.mem_zeros i).mp hi
    rw [show a i = none from ite_eq_right hn] at heq
    cases heq
  have eq := (Replica.display_eq _).mp he false a ⟨ho,hz⟩
  have hw : (s,w) = (t,u) := congrArg Prod.fst eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
  have h (i : Role n d) (hi : i ∈ B) : r (b i) none = l (b i) none := by
    have hr : (a (b i)).map (r (b i)) = (a (b i)).map (l (b i)) :=
      congrFun (congrArg Prod.snd eq) (b i)
    have hm : b i ∈ B.map b := mem_map.mpr ⟨_,hi,rfl⟩
    simpa only [a,ite_eq_left hm,Option.map_some,Option.some.injEq] using hr
  apply congrArg (v.msgRatio (T.map s) (B.map s))
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  obtain ⟨i,hi,eqi⟩ := mem_map.mp j.property
  change r ((align b s).symm j.val) none = l ((align b s).symm j.val) none
  rw [← eqi,← align_apply b s i,Equiv.symm_apply_apply]
  exact h i hi

theorem mixNative_eq : v.mixNative p b T B D =
    fun y => v.mixProduct p b T D y * v.mixLikelihood p b T B D y := by
  funext y
  rw [mixNative,v.mixProduct_eq,repNative,mul_assoc]
  rfl

theorem mixSplit_eq : v.mixSplit p b T B D =
    fun y => v.mixNative p b T B D y * v.mixRatio b T B D y := by
  funext y
  rw [mixSplit,mixNative,repSplit,mul_assoc]
  rfl

private theorem uniform_bound {E : Type} [Fintype E] [Nonempty E] (x : E → ℝ)
    (C : ℝ) (h : ∀ i, x i ≤ C) : ∑ i, (Fintype.card E : ℝ)⁻¹ * x i ≤ C := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ (Fintype.card E : ℝ)⁻¹)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

variable (hp : v.Marginals p)

include hp

theorem mixNative_nn (y : MixSpace n d k D X) : 0 ≤ v.mixNative p b T B D y :=
  mul_nonneg (by positivity) (v.repNative_nn p _ _ D hp _)

theorem mixSplit_nn (y : MixSpace n d k D X) : 0 ≤ v.mixSplit p b T B D y :=
  mul_nonneg (by positivity) (v.repSplit_nn p _ _ D hp _)

theorem mixNative_sum : ∑ y, v.mixNative p b T B D y = 1 := by
  let : Nonempty (Sample n d k) := ⟨b⟩
  have h := v.mixNative_test p b T B D (fun _ _ => 1)
  simp only [mul_one,v.repNative_sum p _ _ _ hp,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.trans (mul_inv_cancel₀ (by positivity))

theorem mixSplit_sum : ∑ y, v.mixSplit p b T B D y = 1 := by
  let : Nonempty (Sample n d k) := ⟨b⟩
  have h := v.mixSplit_test p b T B D (fun _ _ => 1)
  simp only [mul_one,v.repSplit_sum p _ _ _ hp,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.trans (mul_inv_cancel₀ (by positivity))

theorem mixNative_cost {C : ℝ} (hc : 0 ≤ C) (hw : v.setup.Within C) :
    kl (v.mixNative p b T B D) (v.mixProduct p b T D) ≤ C * ((T ∪ B).card : ℝ)^2 := by
  let : Nonempty (Sample n d k) := ⟨b⟩
  have he : (Fintype.card (Sample n d k) : ℝ)⁻¹ ≠ 0 := by positivity
  have h := v.mixNative_test p b T B D (fun s z => Real.log
    (v.repNative p (T.map s) (B.map s) D z / v.repProduct p (T.map s) D z))
  simp only [kl,mixNative,v.mixProduct_eq,mul_div_mul_left _ _ he]
  refine h.trans_le (uniform_bound _ _ fun s => ?_)
  change kl (v.repNative p (T.map s) (B.map s) D) (v.repProduct p (T.map s) D) ≤ _
  rw [v.repNative_cost p _ _ D hp]
  simpa only [← map_union,card_map] using
    v.splitLikelihood_cost p (T.map s) (B.map s) hp hc hw

theorem mixSplit_cost {C : ℝ} (hw : v.setup.Within C) (ht : 2 ≤ T.card) :
    kl (v.mixSplit p b T B D) (v.mixNative p b T B D) ≤ Real.log 2 * (C * B.card) := by
  let : Nonempty (Sample n d k) := ⟨b⟩
  have he : (Fintype.card (Sample n d k) : ℝ)⁻¹ ≠ 0 := by positivity
  have h := v.mixSplit_test p b T B D (fun s z => Real.log
    (v.repSplit p (T.map s) (B.map s) D z / v.repNative p (T.map s) (B.map s) D z))
  simp only [kl,mixNative,mixSplit,mul_div_mul_left _ _ he]
  refine h.trans_le (uniform_bound _ _ fun s => ?_)
  change kl (v.repSplit p (T.map s) (B.map s) D) (v.repNative p (T.map s) (B.map s) D) ≤ _
  rw [v.repSplit_cost p _ _ D hp]
  simpa only [card_map] using v.msgRatio_cost (T.map s) (B.map s) hw (by rwa [card_map])

end UniversalClique.FiniteSetup
