module

public import UniversalClique.NativeDisclosureEdges

/-!
# From four predictions per pair to public no-signalling arrays

The error of the public marks is charged when disclosing them to the
vertices. The remaining predictions are updated with each pair's own
public mark and then corrected to have exact arm marginals.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open ArrayModel RelativeEntropy MergeUpper Finset
open scoped Classical

variable {n : ℕ} {Ω H V F A L B : Type} [Fintype Ω] [Fintype H] [Fintype V] [Fintype F]
  [Fintype A] [Fintype L] [Fintype B] (p : Ω → ℝ) (h : Ω → H) (v : Ω → Fin n → V)
  (g : V → F) (y : Ω → Pair n → Mark A L) (pub : A → B)

theorem vertex_error (w : H → Fin n → V → ℝ) :
    tv (marginal p (fun z => (h z,v z))) (ArmProduct.site (marginal p h) w) =
      err p v h (fun t a => ∏ i, w t i (a i)) := by
  rw [err,tv,tv,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  simp only [marginal,Prod.mk.injEq,and_comm,ArmProduct.site,ArmRepair.attach]

private theorem pair_sum (f : Pair n → ℝ) (a : ℝ) (hf : ∀ i, f i ≤ a) :
    ∑ i, f i ≤ (n : ℝ)^2 * a := by
  refine (sum_le_sum (s := univ) fun i _ => hf i).trans_eq ?_
  simp [Pair,pow_two]

theorem disclosed_vertices (w : H → Fin n → V → ℝ) (ε η : ℝ)
    (hp1 : ∑ z, p z = 1) (hw : ∀ t i a, 0 ≤ w t i a)
    (hw1 : ∀ t i, ∑ a, w t i a = 1) (hv : err p v h (fun t a => ∏ i, w t i (a i)) ≤ η)
    (ht : ∀ i : Pair n, Four p h v g y pub i ε) :
    ∃ u : Announced n H F B → Fin n → V → ℝ,
      (∀ t i a, 0 ≤ u t i a) ∧ (∀ t i, ∑ a, u t i a = 1) ∧
      err p v (announced h v g y pub) (fun t a => ∏ i, u t i (a i)) ≤
        2 * (η + (n : ℝ)^2 * ε) := by
  choose K hK hK1 hKe using fun i => (ht i).public
  let M (t : H) (u : Fin n → F) (i : Pair n) := K i (t,u)
  let u (t : Announced n H F B) (i : Fin n) := update (w t.1 i) g (t.2.1 i)
  refine ⟨u,fun _ _ => update_nn _ _ (hw _ _) _,fun _ _ => update_sum _ _ (hw1 _ _) _,?_⟩
  have he := disclose_vertices (marginal p h) w (fun _ _ => g) M p h v
    (fun z j => pub (y z j).1) hp1 ((total _ _).trans hp1) hw hw1 (fun _ _ _ => hK _ _)
    (fun _ _ _ => hK1 _ _)
  rw [vertex_error] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add hv (pair_sum _ ε hKe)) (by norm_num))

/-- The same public law and the same vertex and edge observations are
used throughout. A single family of exact kernels works for all public
values, with a joint TV error independent of the alphabet sizes. -/
theorem disclose_array (dummy : A) (w : H → Fin n → V → ℝ) (ε η : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hε : 0 ≤ ε) (hw : ∀ t i a, 0 ≤ w t i a)
    (hw1 : ∀ t i, ∑ a, w t i a = 1) (hv : err p v h (fun t a => ∏ i, w t i (a i)) ≤ η)
    (hs : ∀ i : Pair n, i.1 < i.2 → ∀ z, pub (y z i).1 = pub (y z i).2.1)
    (hf : ∀ i : Pair n, ¬ i.1 < i.2 → ∃ a, ∀ z, y z i = a)
    (ht : ∀ i : Pair n, i.1 < i.2 → Four p h v g y pub i ε) :
    ∃ b : Announced n H F B → Kernels n V A L, (∀ t, (b t).dummy = dummy) ∧
      err p (fun z => (b (announced h v g y pub z)).draw (v z) (y z))
        (announced h v g y pub) (fun t => (b t).law) ≤ 2 * η + 12 * (n : ℝ)^2 * ε := by
  have hall (i : Pair n) : Four p h v g y pub i ε := by
    by_cases hi : i.1 < i.2
    · exact ht i hi
    obtain ⟨a,ha⟩ := hf i hi
    exact Four.filler h v g y pub p i ε hε a ha
  obtain ⟨u,hu,hu1,hev⟩ := disclosed_vertices p h v g y pub w ε η hp1 hw hw1 hv hall
  obtain ⟨a,k,ha,ha1,hk,hk1,he⟩ := disclosed_charges p h v g y pub ε hε hs hf ht
  obtain ⟨b,hd,_,_,_,hb⟩ := repair_array p (announced h v g y pub) v y u a k dummy
    hp hp1 hu hu1 ha ha1 hk hk1
  refine ⟨b,hd,hb.trans ((add_le_add hev (pair_sum _ _ he)).trans_eq ?_)⟩
  ring

end UniversalClique.ArmRepair
