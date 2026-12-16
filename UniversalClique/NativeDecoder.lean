module

public import UniversalClique.NativeChannel
public import UniversalClique.NativeProbeLaw

/-!
# The original pair tests on the extended experiment

There is one test per pair, usable for either secret value. It reads the
two selected real keys, the setup's public value, the message and the
choice of indices. A separate comparison is needed to implement its bit
from the observations of the array model.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid RelativeEntropy FiniteScore Finset
open scoped Classical

private theorem mass_flag {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (g : Ω → Bool) (s : Bool) :
    marginal q g s = ∑ x, q x * (if g x = s then 1 else 0) := by
  refine sum_congr rfl fun x _ => ?_
  by_cases he : g x = s <;> simp [he]

private theorem mix_error {I Ω X P : Type} {R : ℕ}
    [Fintype I] [Fintype Ω] [Fintype X] [Fintype P]
    {A : I × Assignment 1 R P → Type} [∀ j, Fintype (A j)]
    (w : I × Assignment 1 R P → ℝ) (q : ∀ j, A j → ℝ) (K : ∀ j, A j → Ω × X → ℝ)
    (g : Native.Sample (I × Ω) P R × X → Bool) (s : Bool) (c : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (he : ∀ j, marginal (push (K j) (q j)) (g ∘ label j) s ≤ c) :
    marginal (mix w (attachIndex K) q) g s ≤ c := by
  let f := fun y => if g y = s then (1 : ℝ) else 0
  have hf : marginal (mix w (attachIndex K) q) g s =
      ∑ y, mix w (attachIndex K) q y * f y := by
    exact mass_flag _ _ _
  rw [hf]
  simp only [mix,sum_mul,mul_assoc]
  rw [sum_comm]
  refine le_trans (b := ∑ j, w j * c) (sum_le_sum fun j _ => ?_) (by rw [← sum_mul,hw1,one_mul])
  rw [← mul_sum,push_test]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have h : (∑ a, q j a * ∑ y, attachIndex K j a y * f y) =
      ∑ y, push (K j) (q j) y * f (label j y) := by
    rw [push_test]
    exact sum_congr rfl fun a _ => congrArg (q j a * ·) (marginal_sum _ (label j) f)
  rw [h]
  exact (mass_flag _ (g ∘ label j) s).symm.trans_le (he j)

variable {k n d D R : ℕ} {P E X : Type} [Fintype X]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (hp : v.Marginals p)

include hp in
private theorem extend_error {δ : ℝ} (T B : Finset (Fin k)) (ha : v.Accurate δ)
    (s : Bool) (g : FiniteSetup.Triple T B X → Bool) :
    marginal (push (v.extend p t T B) (v.actual T B s))
      (g ∘ FiniteSetup.recoverTriple T B) (!s) = marginal (v.actual T B s) g (!s) := by
  have hn : ∀ a, 0 ≤ v.actual T B s a := fun _ => mul_nonneg (by norm_num) (weights_nn _ _)
  have h := v.extend_test p t T B hp _ hn (v.actual_portion p t T B hp ha s)
    (fun a _ => if g a = !s then 1 else 0)
  have hm (x : X) : ∑ w : FiniteSetup.Probes k t X, FiniteSetup.probeMass p x w = 1 :=
    ArmProduct.prod_sum (p := fun a (_ : Fin (t+1)) (r : Fin k → X) => ∏ i, p a i (r i))
      (fun a _ => ArmProduct.prod_sum hp.norm a) x
  simp only [← sum_mul,hm,one_mul] at h
  rw [mass_flag,mass_flag]
  exact h

def selectedKey (f : Slots n D ↪ Slots 1 R) (j : Selection P E k R) (i : Fin n) :
    ↥(selected f j) := ⟨keyTargets j.1 f j.2 i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩

def rawTest {t : ℕ} (f : Slots n D ↪ Slots 1 R) (i a : Fin n)
    (g : Selection P E k R → X × X × X × X → Bool) (y : Experiment k t R X P E × X) :=
  let j := (y.1.1.1,y.1.2)
  let w := y.1.1.2.1
  g j (w.1,y.2,w.2 (selectedKey f j i).val,w.2 (selectedKey f j a).val)

variable [Fintype P] [DecidableEq P] [Fintype E]
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (hf : Placed d f) (l : ℕ)

omit [DecidableEq P] in
theorem channel_decodes {δ : ℝ} (ha : v.Accurate δ) (hn : 2 ≤ n)
    (i a : Fin n) (hia : i ≠ a) :
    ∃ g : Selection P E k R → X × X × X × X → Bool, ∀ s,
      marginal ((channel v p t hp hP hk hd f hf l).law v s) (rawTest f i a g) (!s) ≤ 2 * δ := by
  have h (j : Selection P E k R) : 2 ≤ (selected f j).card :=
    hn.trans_eq (clique_card j.1 f j.2).symm
  have hne (j : Selection P E k R) : selectedKey f j i ≠ selectedKey f j a :=
    fun e => hia ((keyTargets j.1 f j.2).injective (congrArg Subtype.val e))
  choose g hg using fun j => v.outside_decoding ha (h j) (outsiders hd f l j) _ _ (hne j)
  let b := channel v p t hp hP hk hd f hf l
  refine ⟨g,fun s => mix_error b.w
    (fun j => v.actual (selected f j) (outsiders hd f l j) s)
    (fun j => v.extend p t (selected f j) (outsiders hd f l j)) _ _ _ b.nn b.norm ?_⟩
  intro j
  exact (extend_error v p t hp _ _ ha s
    (FiniteSetup.pairTest (selectedKey f j i) (selectedKey f j a) (g j))).trans_le (hg j s)

end UniversalClique.Native
