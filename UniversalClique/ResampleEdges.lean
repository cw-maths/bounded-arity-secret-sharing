module

public import UniversalClique.ArrayLaw
public import UniversalClique.EdgeError

/-!
# From individual resampling errors to a joint product law

The retained record for one edge consists of the vertices and all
other edges. It is encoded as the function inserting a new value at
the missing position. Replacement errors add with no alphabet factor.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open ArrayModel RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω X V I T : Type} [Fintype Ω] [Fintype X] [Fintype V]
  [Fintype I] [dec : DecidableEq I] [Fintype T]

theorem tv_test (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1) (δ : ℝ)
    (h : ∀ f : X → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      ∑ z, p z * f z ≤ (∑ z, q z * f z) + δ) : tv p q ≤ δ := by
  let f := fun z => if p z ≤ q z then (0 : ℝ) else 1
  have H := h f (by intro z; unfold f; split <;> norm_num)
  have he : ∑ z, |p z - q z| =
      ∑ z, (2 * (p z * f z - q z * f z) - (p z - q z)) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : p z ≤ q z
    · simp [f,hz,abs_of_nonpos (sub_nonpos.mpr hz)]
    simp [f,hz,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hz))]
    ring
  rw [tv,he,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,hp,hq]
  linarith only [H]

abbrev Rest (V I T : Type) := V × (T → I → T)

def rest (v : Ω → V) (y : Ω → I → T) (i : I) (z : Ω) : Rest V I T :=
  (v z,fun a => Function.update (y z) i a)

def loss [DecidableEq T] (p : Ω → ℝ) (v : Ω → V) (y : Ω → I → T) (k : V → I → T → ℝ) (i : I) :=
  err p (fun z => y z i) (rest v y i) (fun t => k t.1 i)

theorem average_unit (w f : T → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ ∑ a, w a * f a ∧ ∑ a, w a * f a ≤ 1 :=
  ⟨sum_nonneg fun a _ => mul_nonneg (hw a) (hf a).1,
    (sum_le_sum fun a _ => mul_le_of_le_one_right (hw a) (hf a).2).trans_eq hw1⟩

theorem integrate_bound [DecidableEq T] (p : Ω → ℝ) (v : Ω → V) (y : Ω → I → T)
    (k : V → I → T → ℝ) (hp1 : ∑ z, p z = 1)
    (hk : ∀ b i a, 0 ≤ k b i a) (hk1 : ∀ b i, ∑ a, k b i a = 1)
    (l : List I) (f : V → (I → T) → ℝ) (hf : ∀ b t, 0 ≤ f b t ∧ f b t ≤ 1) :
    (∑ z, p z * f (v z) (y z)) ≤
      (∑ z, p z * ReadTwo.integrate (k (v z)) l (f (v z)) (y z)) +
        (l.map (loss p v y k)).sum := by
  induction l generalizing f with
  | nil => simp [ReadTwo.integrate]
  | cons i l ih =>
    let g := fun b t => ∑ a, k b i a * f b (Function.update t i a)
    have hg (b t) : 0 ≤ g b t ∧ g b t ≤ 1 :=
      average_unit _ _ (hk b i) (hk1 b i) (fun _ => hf _ _)
    have he := change_edge p (fun z => y z i) (rest v y i) (fun t => k t.1 i)
      hp1 (fun t => hk1 t.1 i) (fun z => f z.2.1 (z.2.2 z.1)) (fun _ => hf _ _)
    have hh : (∑ z, p z * f (v z) (y z)) ≤ (∑ z, p z * g (v z) (y z)) + loss p v y k i := by
      simpa only [g,loss,rest,Function.update_eq_self] using he
    refine hh.trans ((add_le_add_left (ih g hg) _).trans_eq ?_)
    rw [List.map_cons,List.sum_cons,add_assoc,add_comm (l.map _).sum]
    have eq : dec = (fun a b : I => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    unfold g
    rw [eq]
    simp only [ReadTwo.integrate]

/-- Joint replacement with the observed vertex distribution changed to w.
The same deterministic output map is used on both sides. -/
theorem resample_all [DecidableEq T] (p : Ω → ℝ) (v : Ω → V) (y : Ω → I → T) (w : V → ℝ)
    (k : V → I → T → ℝ) (draw : V → (I → T) → X) (hp1 : ∑ z, p z = 1)
    (hw : ∑ b, w b = 1) (hk : ∀ b i a, 0 ≤ k b i a) (hk1 : ∀ b i, ∑ a, k b i a = 1) :
    tv (marginal p (fun z => draw (v z) (y z)))
      (marginal (ArmProduct.site w k) (fun z => draw z.1 z.2)) ≤
      tv (marginal p v) w + ∑ i, loss p v y k i := by
  apply tv_test _ _ ((total _ _).trans hp1) ((total _ _).trans (ArmProduct.site_sum hw hk1))
  intro f hf
  rw [marginal_sum,marginal_sum,Fintype.sum_prod_type]
  let F b t := f (draw b t)
  let G b := ∑ t : I → T, (∏ i, k b i (t i)) * F b t
  have hG (b) : 0 ≤ G b ∧ G b ≤ 1 :=
    average_unit _ _ (fun _ => prod_nonneg fun _ _ => hk _ _ _) (ArmProduct.prod_sum hk1 b)
      (fun _ => hf _)
  have ht := change_test (marginal p v) w G ((total _ _).trans hp1) hw hG
  rw [marginal_sum,one_mul] at ht
  have hh := integrate_bound p v y k hp1 hk hk1 univ.toList F (fun _ _ => hf _)
  simp only [sum_map_toList,integrate_product _ (hk1 _)] at hh
  refine hh.trans ((add_le_add_left ht _).trans_eq ?_)
  simp only [ArmProduct.site,mul_assoc,← mul_sum,G,F,add_assoc]

end UniversalClique.ArmRepair
