module

public import UniversalClique.NativeExtension

/-!
# Independent probes under the extended experiment

After extending a triple by native keys, the original triple can be
read back. The probes then have their full product law given the
original public value, even when the message is retained.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open RelativeEntropy FiniteScore Finset Native
open scoped Classical

variable {k t : ℕ} {X : Type} [Fintype X]

abbrev Probes (k t : ℕ) (X : Type) := Fin (t+1) → Fin k → X

def probeMass (p : X → Fin k → X → ℝ) (x : X) (g : Probes k t X) : ℝ :=
  ∏ j, ∏ i, p x i (g j i)

def recoverTriple (T B : Finset (Fin k)) (y : KeyDraw k t X × X) : Triple T B X :=
  ((portion T B y.1).1,y.2,(portion T B y.1).2)

variable (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (T B : Finset (Fin k))

private theorem probe_test (hp : v.Marginals p) (a : Triple T B X)
    (ha : 0 < marginal (v.probed p t) (portion T B) (a.1,a.2.2))
    (F : Triple T B X → Probes k t X → ℝ) :
    ∑ y, v.extend p t T B a y * F (recoverTriple T B y) y.1.2 =
      ∑ g, probeMass p a.2.2.1 g * F a g := by
  let part (x : X × (Fin k → X)) := ((fun i : T => x.2 i.val),x.1,(fun i : B => x.2 i.val))
  have hm : marginal (v.probed p t) (portion T B) =
      marginal (weights v.keyLaw) part := by
    rw [← v.probed_keys p t hp]
    exact (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) (v.probed p t) Prod.fst part)).symm
  rw [Fintype.sum_prod_type]
  simp only [extend,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  apply mul_left_cancel₀ ha.ne'
  rw [mul_sum]
  simp only [← mul_assoc,ArmRepair.update_mass _ _ (v.probed_nn p t hp)]
  rw [hm,marginal,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : part x = (a.1,a.2.2)
  · have hz : x.1 = a.2.2.1 := congrArg Prod.fst (congrArg Prod.snd h)
    rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have he : portion T B (x,g) = (a.1,a.2.2) := h
    rw [ite_eq_left he,recoverTriple,he]
    simp only [probed,ArmProduct.site,probeMass,hz,mul_assoc]
  rw [ite_eq_right h,zero_mul]
  refine sum_eq_zero fun g _ => ?_
  rw [ite_eq_right (show portion T B (x,g) ≠ (a.1,a.2.2) from h),zero_mul]

theorem extend_test (hp : v.Marginals p) (q : Triple T B X → ℝ)
    (hq : ∀ a, 0 ≤ q a)
    (hm : marginal q (fun a => (a.1,a.2.2)) = marginal (v.probed p t) (portion T B))
    (F : Triple T B X → Probes k t X → ℝ) :
    ∑ y, push (v.extend p t T B) q y * F (recoverTriple T B y) y.1.2 =
      ∑ a, q a * ∑ g, probeMass p a.2.2.1 g * F a g := by
  rw [push_test]
  refine sum_congr rfl fun a _ => ?_
  rcases (hq a).eq_or_lt with h|h
  · simp [← h]
  have ha := marginal_pos hq h (fun a => (a.1,a.2.2))
  rw [hm] at ha
  exact congrArg (q a * ·) (v.probe_test p t T B hp a ha F)

theorem extend_project (hp : v.Marginals p) (q : Triple T B X → ℝ)
    (hq : ∀ a, 0 ≤ q a)
    (hm : marginal q (fun a => (a.1,a.2.2)) = marginal (v.probed p t) (portion T B)) :
    marginal (push (v.extend p t T B) q) (fun y => (recoverTriple T B y,y.1.2)) =
      fun z => q z.1 * probeMass p z.1.2.2.1 z.2 := by
  funext z
  rcases z with ⟨a,g⟩
  have h := v.extend_test p t T B hp q hq hm (fun b r => if (b,r) = (a,g) then 1 else 0)
  simpa [marginal,ite_and,mul_ite] using h

end UniversalClique.FiniteSetup

namespace UniversalClique.FiniteSetup

open RelativeEntropy FiniteScore Finset Native
open scoped Classical

variable {k : ℕ} {X V : Type} [Fintype X]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (T B : Finset (Fin k))

/-- The message, public value, all retained outside keys and one
selected key can be read together with all probes in either branch. -/
theorem extend_private {δ : ℝ} (hp : v.Marginals p) (ha : v.Accurate δ)
    (ht : 2 ≤ T.card) (hb : Disjoint T B) (i : T)
    (g : KeyDraw k t X × X → V)
    (hg : Reads (fun y => (one i (recoverTriple T B y),y.1.2)) g) :
    marginal (push (v.extend p t T B) (v.actual T B false)) g =
      marginal (push (v.extend p t T B) (v.actual T B true)) g := by
  funext x
  let u (y : KeyDraw k t X × X) := (one i (recoverTriple T B y),y.1.2)
  let G (b : X × X × X × (B → X)) (r : Probes k t X) : ℝ :=
    if h : ∃ y, u y = (b,r) then if g h.choose = x then 1 else 0 else 0
  have H (y) : G (one i (recoverTriple T B y)) y.1.2 = if g y = x then 1 else 0 := by
    have h : ∃ w, u w = u y := ⟨y,rfl⟩
    unfold G
    rw [dite_eq_left h,hg _ _ h.choose_spec]
  let F (b : X × X × X × (B → X)) := ∑ r, probeMass p b.2.2.1 r * G b r
  have hm (s) :
      marginal (push (v.extend p t T B) (v.actual T B s)) g x =
        ∑ b, marginal (v.actual T B s) (one i) b * F b := by
    have hq (a) : 0 ≤ v.actual T B s a :=
      mul_nonneg (by norm_num) (weights_nn _ (a.1,(s,a.2.1),a.2.2))
    rw [marginal_sum]
    have he := v.extend_test p t T B hp _ hq (v.actual_portion p t T B hp ha s)
      (fun a r => G (one i a) r)
    simp only [H,mul_ite,mul_one,mul_zero] at he
    exact he
  have h := branch_private v.law (targets T) Prod.fst (message T) (outside B)
    (one i) (v.singleton_private ha ht hb i)
  rw [hm,hm]
  change marginal (v.actual T B false) (one i) = marginal (v.actual T B true) (one i) at h
  rw [h]

end UniversalClique.FiniteSetup
