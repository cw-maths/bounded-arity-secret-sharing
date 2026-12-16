module

public import UniversalClique.PublicRepair
public import UniversalClique.KernelForget

/-!
# Four predictions before public disclosure

For each edge the retained observation is the outside data, all vertices
and every other edge. Only the local input to the predictor changes when
passing from the full edge to either arm or their common public projection.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open FiniteScore RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω X T I U : Type} [Fintype Ω] [Fintype X] [Fintype T] [Fintype I]
  [DecidableEq I] {H V F A L B : Type} [Fintype H] [Fintype V] [Fintype F]
  [Fintype A] [Fintype L] [Fintype B] {n : ℕ}

def Predicts {D : Type} [Fintype D] (p : Ω → ℝ) (x : Ω → X) (r : Ω → D)
    (l : D → U) (ε : ℝ) : Prop :=
  ∃ k : U → X → ℝ, (∀ t a, 0 ≤ k t a) ∧ (∀ t, ∑ a, k t a = 1) ∧
    err p x r (fun t => k (l t)) ≤ ε

variable (p : Ω → ℝ) (h : Ω → H) (v : Ω → Fin n → V) (g : V → F)
  (y : Ω → Pair n → Mark A L) (pub : A → B)

def Four (i : Pair n) (ε : ℝ) : Prop :=
  let r := rest (fun z => (h z,v z)) y i
  Predicts p (fun z => y z i) r
      (fun t => (t.1.1,t.1.2 i.1,t.1.2 i.2)) ε ∧
  Predicts p (fun z => (y z i).1) r
      (fun t => (t.1.1,t.1.2 i.1,g (t.1.2 i.2))) ε ∧
  Predicts p (fun z => (y z i).2.1) r
      (fun t => (t.1.1,g (t.1.2 i.1),t.1.2 i.2)) ε ∧
  Predicts p (fun z => pub (y z i).1) r
      (fun t => (t.1.1,g (t.1.2 i.1),g (t.1.2 i.2))) ε

abbrev Announced (n : ℕ) (H F B : Type) := Public H (Fin n) F (Pair n) B

def announced (z : Ω) : Announced n H F B :=
  (h z,fun i => g (v z i),fun j => pub (y z j).1)

variable {D E G : Type} [Fintype D] [Fintype E] {x : Ω → X} {r : Ω → D}
  {l : D → U} {ε : ℝ}

omit [Fintype X] [Fintype D] in
private theorem err_fibre (x : Ω → X) (r : Ω → D) (k : D → X → ℝ) (a : X) (b : D) :
    marginal p (fun z => (x z,r z)) (a,b) - ArmRepair.attach (marginal p r) k (a,b) =
      marginal (fun z => p z * (atom x a z - k (r z) a)) r b := by
  rw [marginal,ArmRepair.attach,marginal,sum_mul,← sum_sub_distrib,marginal]
  refine sum_congr rfl fun z _ => ?_
  by_cases hr : r z = b <;> by_cases hx : x z = a <;> simp [hr,hx,atom,mul_sub]

theorem err_retain (x : Ω → X) (r : Ω → D) (s : Ω → E)
    (k : D → X → ℝ) (k' : E → X → ℝ) (hr : Reads r s)
    (hk : ∀ z, k (r z) = k' (s z)) : err p x s k' ≤ err p x r k := by
  simp only [err,tv,Fintype.sum_prod_type,err_fibre,hk]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => fibre_l1_forget _ r s hr)
    (by norm_num)

variable {p}

theorem Predicts.retain (a : Predicts p x r l ε) (s : Ω → E) (l' : E → G)
    (f : G → U) (hr : Reads r s) (hf : ∀ z, f (l' (s z)) = l (r z)) :
    Predicts p x s l' ε := by
  obtain ⟨k,hk,hk1,he⟩ := a
  refine ⟨k ∘ f,fun _ => hk _,fun _ => hk1 _,?_⟩
  exact (err_retain p x r s _ _ hr (fun z => congrArg k (hf z).symm)).trans he

theorem Predicts.disclose (a : Predicts p x r l ε) (b : X → B) (s : Ω → E) (l' : E → G)
    (f : G → U) (q : G → B) (hr : Reads (fun z => (b (x z),r z)) s)
    (hf : ∀ z, f (l' (s z)) = l (r z)) (hq : ∀ z, q (l' (s z)) = b (x z)) :
    Predicts p x s l' (2 * ε) := by
  obtain ⟨k,hk,hk1,he⟩ := a
  refine ⟨fun t => update (k (f t)) b (q t),fun _ => update_nn _ b (hk _) _,
    fun _ => update_sum _ b (hk1 _) _,?_⟩
  have hb := reveal_error p x r (fun t => k (l t)) b (fun _ => hk _) (fun _ => hk1 _)
  refine (err_retain p x _ s _ _ hr ?_).trans (hb.trans (mul_le_mul_of_nonneg_left he
    (by norm_num)))
  intro z
  simp only [hf,hq]

theorem Predicts.constant (p : Ω → ℝ) (x : Ω → X) (r : Ω → D) (l : D → U) (ε : ℝ)
    (hε : 0 ≤ ε) (a : X) (ha : ∀ z, x z = a) : Predicts p x r l ε := by
  let k : U → X → ℝ := fun _ t => if a = t then 1 else 0
  refine ⟨k,fun _ _ => by unfold k; split <;> norm_num,fun _ => by simp [k],?_⟩
  have he : marginal p (fun z => (x z,r z)) = ArmRepair.attach (marginal p r) (fun t => k (l t)) := by
    funext w
    rcases w with ⟨u,t⟩
    by_cases hu : a = u <;> simp [marginal,ArmRepair.attach,ha,hu,k]
  simp only [err,he,tv,sub_self,abs_zero,sum_const_zero,zero_div]
  exact hε

omit [Fintype F] in
theorem Four.filler (p : Ω → ℝ) (i : Pair n) (ε : ℝ) (hε : 0 ≤ ε)
    (a : Mark A L) (ha : ∀ z, y z i = a) : Four p h v g y pub i ε :=
  ⟨Predicts.constant _ _ _ _ _ hε a ha,
    Predicts.constant _ _ _ _ _ hε a.1 (fun z => congrArg Prod.fst (ha z)),
    Predicts.constant _ _ _ _ _ hε a.2.1 (fun z => congrArg (fun w => w.2.1) (ha z)),
    Predicts.constant _ _ _ _ _ hε (pub a.1) (fun z => congrArg (fun w => pub w.1) (ha z))⟩

end UniversalClique.ArmRepair
