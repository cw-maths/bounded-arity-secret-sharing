module

public import UniversalClique.OutsideComparison

/-!
# Message density of the split reference

Keep the true joint key law. Start with an independent draw of the
requested message given the public observation. The change to the
split reference has a density using only the outside keys, public
observation and message. In particular no zero target copy is needed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open RelativeEntropy FiniteScore Finset
open scoped Classical

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X) (T B : Finset (Fin k))

/-- The value on an absent public atom is zero. -/
def messageKernel (z m : X) : ℝ :=
  weights (v.law.map (fun w => (message T w,w.2.1))) (m,z) /
    weights (v.law.map (fun w => w.2.1)) z

def messageProduct (a : Triple T B X) : ℝ :=
  marginal (v.original T B) (fun t => (t.1,t.2.2)) (a.1,a.2.2) *
    v.messageKernel T a.2.2.1 a.2.1

def outsideMessage :=
  weights (v.law.map (fun w => (targets B w, message T w, w.2.1)))

def msgRatio (u : X × X × (B → X)) : ℝ :=
  v.outsideMessage T B (u.2.2,u.1,u.2.1) /
    splitLaw (v.outsideMessage T B) (u.2.2,u.1,u.2.1)

omit [Fintype X] in
theorem messageKernel_nn (z m : X) : 0 ≤ v.messageKernel T z m :=
  div_nonneg (weights_nn _ _) (weights_nn _ _)

theorem messageKernel_sum (z : X) (hz : 0 < weights (v.law.map (fun w => w.2.1)) z) :
    ∑ m, v.messageKernel T z m = 1 := by
  let q := weights (v.law.map (fun w => (message T w,w.2.1)))
  have he := marginal_sum q Prod.snd (fun x => if x = z then 1 else 0)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
  unfold q at he
  rw [weights_map,PMF.map_comp] at he
  unfold messageKernel
  rw [← sum_div,← he]
  exact div_self hz.ne'

theorem messageProduct_nn (a : Triple T B X) : 0 ≤ v.messageProduct T B a :=
  mul_nonneg (marginal_nonneg (v.original_nn T B) _ _) (v.messageKernel_nn T _ _)

theorem msgRatio_nn (u : X × X × (B → X)) : 0 ≤ v.msgRatio T B u :=
  div_nonneg (weights_nn _ _) (split_nn _ (weights_nn _) _)

theorem messageProduct_sum : ∑ a, v.messageProduct T B a = 1 := by
  let h := fun t : Triple T B X => (t.1,t.2.2)
  have hz : marginal (v.original T B) (fun t => t.2.2.1) =
      weights (v.law.map (fun w => w.2.1)) := by
    unfold original withBit
    rw [weights_map,weights_map,PMF.map_comp,PMF.map_comp]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := X) (α₂ := X × (B → X))]
  conv_lhs =>
    arg 2; ext t; rw [sum_comm]
  let g := fun t : (T → X) × X × (B → X) => ∑ m, v.messageKernel T t.2.1 m
  have he := marginal_sum (v.original T B) h g
  rw [Fintype.sum_prod_type] at he
  change (∑ t, ∑ u, ∑ m, marginal (v.original T B) h (t,u) * v.messageKernel T u.1 m) = _
  simp only [← mul_sum]
  refine he.trans ?_
  rw [← v.original_sum T B]
  refine sum_congr rfl fun t _ => ?_
  rcases (v.original_nn T B t).eq_or_lt with ht|ht
  · rw [← ht,zero_mul]
  have hp := marginal_pos (v.original_nn T B) ht (fun a => a.2.2.1)
  rw [hz] at hp
  exact (congrArg (v.original T B t * ·) (v.messageKernel_sum T _ hp)).trans (mul_one _)

theorem outsideMessage_eq (a : Triple T B X) :
    v.outsideMessage T B (a.2.2.2,a.2.1,a.2.2.1) =
      marginal (v.original T B) Prod.snd a.2 := by
  let f := fun u : X × X × (B → X) => (u.2.2,u.1,u.2.1)
  have h : marginal (marginal (v.original T B) Prod.snd) f = v.outsideMessage T B := by
    unfold original withBit
    rw [weights_map,weights_map,weights_map,PMF.map_comp,PMF.map_comp,PMF.map_comp]
    rfl
  have hf : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h'
    simpa only [f,Prod.mk.injEq,and_comm,and_left_comm,and_assoc] using h'
  rw [← h]
  change marginal _ f (f a.2) = _
  simp only [marginal,hf.eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem outside_split_factor (a : Triple T B X) :
    splitLaw (v.outsideMessage T B) (a.2.2.2,a.2.1,a.2.2.1) =
      marginal (v.original T B) (fun t => t.2.2) a.2.2 * v.messageKernel T a.2.2.1 a.2.1 := by
  have he : marginal (v.outsideMessage T B) (fun b => (b.1,b.2.2)) (a.2.2.2,a.2.2.1) =
      marginal (v.original T B) (fun t => t.2.2) a.2.2 := by
    let f := Prod.swap (α := X) (β := B → X)
    have hh : marginal (marginal (v.original T B) (fun t => t.2.2)) f =
        marginal (v.outsideMessage T B) (fun b => (b.1,b.2.2)) := by
      unfold original withBit outsideMessage
      simp only [weights_map,PMF.map_comp]
      rfl
    rw [← hh]
    change marginal _ f (f a.2.2) = _
    simp only [marginal,f,Prod.swap_inj,sum_ite_eq',mem_univ,ite_true]
  rw [splitLaw,he,mul_div_assoc]
  unfold outsideMessage messageKernel
  simp only [weights_map,PMF.map_comp]
  rfl

theorem comparison_ratio (a : Triple T B X) :
    v.comparison T B a = v.messageProduct T B a * v.msgRatio T B a.2 := by
  let q := v.outsideMessage T B
  let b := (a.2.2.2,a.2.1,a.2.2.1)
  let n := marginal (v.original T B) (fun t => (t.1,t.2.2)) (a.1,a.2.2)
  let u := marginal (v.original T B) (fun t => t.2.2) a.2.2
  let p := v.messageKernel T a.2.2.1 a.2.1
  change n * marginal (v.original T B) Prod.snd a.2 / u = n * p * (q b / splitLaw q b)
  rw [← v.outsideMessage_eq T B a]
  change n * q b / u = _
  rcases (show 0 ≤ q b from weights_nn _ _).eq_or_lt with hb|hb
  · simp [← hb]
  have hp : 0 < u * p := (v.outside_split_factor T B a) ▸ split_dom q (weights_nn _) b hb
  have he : splitLaw q b = u * p := v.outside_split_factor T B a
  rw [he]
  have hu : u ≠ 0 := left_ne_zero_of_mul hp.ne'
  have hm : p ≠ 0 := right_ne_zero_of_mul hp.ne'
  field_simp

theorem messageProduct_dom (a : Triple T B X) (ha : 0 < v.comparison T B a) :
    0 < v.messageProduct T B a := by
  rw [v.comparison_ratio] at ha
  exact pos_of_mul_pos_left ha (v.msgRatio_nn T B _)

end UniversalClique.FiniteSetup
