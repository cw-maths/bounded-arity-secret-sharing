module

public import UniversalClique.NativeDecoder

/-!
# Reading the split experiment directly from a triple and independent probes

Average first over the choice of the two injections, then over the triple,
and finally over the product of key marginals given its public value.
The equality holds for every real test and for each of the three laws,
including tests which use the original message.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy FiniteScore
open scoped Classical

variable {k n d D R : ℕ} {P E X : Type}
    (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)

abbrev Inputs (X : Type) (j : Selection P E k R) :=
  FiniteSetup.Triple (selected f j) (outsiders hd f l j) X

def testOnInputs {t : ℕ}
    (F : ∀ j : Selection P E k R, Inputs hd f l X j → FiniteSetup.Probes k t X → ℝ)
    (y : Experiment k t R X P E × X) : ℝ :=
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  F j (FiniteSetup.recoverTriple (selected f j) (outsiders hd f l j) (y.1.1.2,y.2)) y.1.1.2.2

variable [Fintype X] [Fintype P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (hp : v.Marginals p)

def probeMean (q : ∀ j : Selection P E k R, Inputs hd f l X j → ℝ)
    (F : ∀ j : Selection P E k R, Inputs hd f l X j → FiniteSetup.Probes k t X → ℝ) : ℝ :=
  ∑ j : Selection P E k R, (Fintype.card (Selection P E k R) : ℝ)⁻¹ *
    ∑ a, q j a * ∑ g, FiniteSetup.probeMass p a.2.2.1 g * F j a g

include hp in
private theorem probe_test (q : ∀ j : Selection P E k R, Inputs hd f l X j → ℝ)
    (hq : ∀ j a, 0 ≤ q j a)
    (hm : ∀ j, marginal (q j) (fun a => (a.1,a.2.2)) =
      marginal (v.probed p t) (FiniteSetup.portion (selected f j) (outsiders hd f l j)))
    (F : ∀ j : Selection P E k R, Inputs hd f l X j → FiniteSetup.Probes k t X → ℝ) :
    let K := fun j : Selection P E k R => v.extend p t (selected f j) (outsiders hd f l j)
    let w := fun _ : Selection P E k R => (Fintype.card (Selection P E k R) : ℝ)⁻¹
    (∑ y, mix w (attachIndex K) q y * testOnInputs hd f l F y) = probeMean hd f l p t q F := by
  intro K w
  simp only [mix,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  refine congrArg (w j * ·) (Eq.trans ?_ (v.extend_test p t _ _ hp _ (hq j) (hm j) (F j)))
  rw [push_test,push_test]
  exact sum_congr rfl fun a _ => congrArg (q j a * ·)
    (marginal_sum (K j a) (label j) (testOnInputs hd f l F))

variable [DecidableEq P] (hP : 2 * (R+1) ≤ Fintype.card P)
  (hk : Fintype.card P + Fintype.card E ≤ k) (hf : Placed d f)

omit [DecidableEq P] in
theorem channel_ref_test
    (F : ∀ j : Selection P E k R, Inputs hd f l X j → FiniteSetup.Probes k t X → ℝ) :
    (∑ y, (channel v p t hp hP hk hd f hf l).refLaw v y * testOnInputs hd f l F y) =
      probeMean hd f l p t (fun j => v.comparison (selected f j) (outsiders hd f l j)) F :=
  probe_test hd f l v p t hp _ (fun _ => split_nn _ (v.original_nn _ _))
    (fun _ => v.ref_portion p t _ _ hp) F

omit [DecidableEq P] in
theorem channel_actual_test {δ : ℝ} (ha : v.Accurate δ) (s : Bool)
    (F : ∀ j : Selection P E k R, Inputs hd f l X j → FiniteSetup.Probes k t X → ℝ) :
    (∑ y, (channel v p t hp hP hk hd f hf l).law v s y * testOnInputs hd f l F y) =
      probeMean hd f l p t (fun j => v.actual (selected f j) (outsiders hd f l j) s) F :=
  probe_test hd f l v p t hp _ (fun _ _ => mul_nonneg (by norm_num) (weights_nn _ _))
    (fun _ => v.actual_portion p t _ _ hp ha s) F

def publicInputs {t : ℕ} {A : Type}
    (G : ∀ j : Selection P E k R, X × X × (↥(outsiders hd f l j) → X) →
      FiniteSetup.Probes k t X → A) (y : Experiment k t R X P E × X) : A :=
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  G j (y.2,y.1.1.2.1.1,fun i => y.1.1.2.1.2 i.val) y.1.1.2.2

omit [DecidableEq P] in
/-- All observations made from the assignment, message, original public
value, actual outsiders and probes have the same law under the split
reference as in either secret branch. -/
theorem channel_public {δ : ℝ} (ha : v.Accurate δ) (hn : 2 ≤ n) (s : Bool) {A : Type}
    (G : ∀ j : Selection P E k R, X × X × (↥(outsiders hd f l j) → X) →
      FiniteSetup.Probes k t X → A) :
    let a := channel v p t hp hP hk hd f hf l
    marginal (a.law v s) (publicInputs hd f l G) =
      marginal (a.refLaw v) (publicInputs hd f l G) := by
  intro a
  funext z
  let F := fun (j : Selection P E k R) (w : Inputs hd f l X j) (g : FiniteSetup.Probes k t X) =>
    if G j w.2 g = z then (1 : ℝ) else 0
  have he (q : Experiment k t R X P E × X → ℝ) :
      marginal q (publicInputs hd f l G) z = ∑ y, q y * testOnInputs hd f l F y := by
    simp only [marginal,testOnInputs,F,mul_ite,mul_one,mul_zero]
    rfl
  rw [he,he]
  refine (channel_actual_test hd f l v p t hp hP hk hf ha s F).trans
    (Eq.trans ?_ (channel_ref_test hd f l v p t hp hP hk hf F).symm)
  refine sum_congr rfl fun j _ => congrArg ((Fintype.card (Selection P E k R) : ℝ)⁻¹ * ·) ?_
  let T := selected f j
  let B := outsiders hd f l j
  have ht : 2 ≤ T.card := hn.trans_eq (clique_card j.1 f j.2).symm
  have h := branch_private v.law (FiniteSetup.targets T) Prod.fst (FiniteSetup.message T)
    (FiniteSetup.outside B) Prod.snd (v.message_private ha ht (selected_disjoint hd f l j hf))
  have hc : marginal (v.actual T B s) Prod.snd = marginal (v.comparison T B) Prod.snd :=
    (common_projection _ _ h s).trans (split_second _ (v.original_nn T B)).symm
  let H := fun b : X × X × (B → X) =>
    ∑ g : FiniteSetup.Probes k t X, FiniteSetup.probeMass p b.2.1 g *
      (if G j b g = z then (1 : ℝ) else 0)
  exact (marginal_sum (v.actual T B s) Prod.snd H).symm.trans
    ((congrArg (fun q => ∑ b, q b * H b) hc).trans (marginal_sum _ _ H))

end UniversalClique.Native
