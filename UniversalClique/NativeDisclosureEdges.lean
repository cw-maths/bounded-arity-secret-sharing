module

public import UniversalClique.NativeDisclosure

/-!
# Updating local predictions and specifying both orientations

The public value of an edge can be recovered from either arm. After
revealing it we can therefore keep both arm kernels local. Their inputs
include a full vertex at just one endpoint.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open FiniteScore RelativeEntropy MergeUpper Finset
open scoped Classical

variable {n : ℕ} {Ω H V F A L B : Type} [Fintype Ω] [Fintype H] [Fintype V] [Fintype F]
  [Fintype A] [Fintype L] [Fintype B] (p : Ω → ℝ) (h : Ω → H) (v : Ω → Fin n → V)
  (g : V → F) (y : Ω → Pair n → Mark A L) (pub : A → B)

omit [Fintype A] [Fintype H] [Fintype V] [Fintype B] [Fintype Ω] [Fintype L] in
theorem public_rest (i : Pair n) :
    Reads (rest (fun z => (h z,v z)) y i)
      (rest (fun z => (h z,v z)) (fun z j => pub (y z j).1) i) := by
  intro z w e
  have he₀ := congrArg Prod.fst e
  refine Prod.ext he₀ (funext fun a => funext fun j => ?_)
  have he := congrFun (congrFun (congrArg Prod.snd e) (y z i)) j
  by_cases hj : j = i
  · subst j
    simp [rest]
  simp only [rest,Function.update_of_ne hj] at he ⊢
  rw [he]

omit [Fintype A] [Fintype F] [Fintype H] [Fintype V] [Fintype B] [Fintype Ω] [Fintype L] in
theorem announced_rest (i : Pair n) (b : Ω → B) (hb : ∀ z, pub (y z i).1 = b z) :
    Reads (fun z => (b z,rest (fun w => (h w,v w)) y i z))
      (rest (fun z => (v z,announced h v g y pub z)) y i) := by
  intro z w e
  have hu : (h z,v z) = (h w,v w) := congrArg (fun t => t.2.1) e
  obtain ⟨hh,hv⟩ := Prod.mk.inj hu
  refine Prod.ext (Prod.ext hv (Prod.ext hh (Prod.ext ?_ (funext fun j => ?_))))
    (congrArg (fun t => t.2.2) e)
  · exact congrArg (fun r i => g (r i)) hv
  by_cases hj : j = i
  · subst j
    exact (hb z).trans ((congrArg Prod.fst e).trans (hb w).symm)
  have he := congrFun (congrFun (congrArg (fun t => t.2.2) e) (y z i)) j
  simp only [rest,Function.update_of_ne hj] at he
  exact congrArg (fun t => pub t.1) he

variable {p h v g y pub} {i : Pair n} {ε : ℝ}

omit [Fintype F] in
theorem Four.public (a : Four p h v g y pub i ε) :
    Predicts p (fun z => pub (y z i).1)
      (rest (fun z => (h z,v z)) (fun z j => pub (y z j).1) i)
      (fun t => (t.1.1,fun j => g (t.1.2 j))) ε :=
  a.2.2.2.retain _ _ (fun t => (t.1,t.2 i.1,t.2 i.2)) (public_rest h v y pub i) (fun _ => rfl)

theorem Four.reveal (a : Four p h v g y pub i ε)
    (hs : ∀ z, pub (y z i).1 = pub (y z i).2.1) :
    let r := rest (fun z => (v z,announced h v g y pub z)) y i
    Predicts p (fun z => y z i) r
      (fun t => (t.1.2,t.1.1 i.1,t.1.1 i.2)) (2 * ε) ∧
    Predicts p (fun z => (y z i).1) r
      (fun t => (t.1.2,t.1.1 i.1)) (2 * ε) ∧
    Predicts p (fun z => (y z i).2.1) r
      (fun t => (t.1.2,t.1.1 i.2)) (2 * ε) := by
  have hr := announced_rest h v g y pub i (fun z => pub (y z i).1) (fun _ => rfl)
  refine ⟨a.1.disclose (fun w => pub w.1) _ _
      (fun t => (t.1.1,t.2)) (fun t => t.1.2.2 i) hr (fun _ => rfl) (fun _ => rfl),
    a.2.1.disclose pub _ _
      (fun t => (t.1.1,t.2,t.1.2.1 i.2)) (fun t => t.1.2.2 i) hr (fun _ => rfl) (fun _ => rfl),
    a.2.2.1.disclose pub _ _
      (fun t => (t.1.1,t.1.2.1 i.1,t.2)) (fun t => t.1.2.2 i)
      (announced_rest h v g y pub i _ hs) (fun _ => rfl) hs⟩

variable (p h v g y pub ε)

theorem revealed_edges (hε : 0 ≤ ε)
    (hs : ∀ i : Pair n, i.1 < i.2 → ∀ z, pub (y z i).1 = pub (y z i).2.1)
    (hf : ∀ i : Pair n, ¬ i.1 < i.2 → ∃ a, ∀ z, y z i = a)
    (ht : ∀ i : Pair n, i.1 < i.2 → Four p h v g y pub i ε) (i : Pair n) :
    let r := rest (fun z => (v z,announced h v g y pub z)) y i
    Predicts p (fun z => y z i) r
      (fun t => (t.1.2,t.1.1 i.1,t.1.1 i.2)) (2 * ε) ∧
    Predicts p (fun z => (y z i).1) r
      (fun t => (t.1.2,t.1.1 i.1)) (2 * ε) ∧
    Predicts p (fun z => (y z i).2.1) r
      (fun t => (t.1.2,t.1.1 i.2)) (2 * ε) := by
  by_cases hi : i.1 < i.2
  · exact (ht i hi).reveal (hs i hi)
  obtain ⟨a,ha⟩ := hf i hi
  have h₀ : 0 ≤ 2 * ε := by positivity
  exact ⟨Predicts.constant _ _ _ _ _ h₀ a ha,
    Predicts.constant _ _ _ _ _ h₀ a.1 (fun z => congrArg Prod.fst (ha z)),
    Predicts.constant _ _ _ _ _ h₀ a.2.1 (fun z => congrArg (fun w => w.2.1) (ha z))⟩

theorem disclosed_charges (hε : 0 ≤ ε)
    (hs : ∀ i : Pair n, i.1 < i.2 → ∀ z, pub (y z i).1 = pub (y z i).2.1)
    (hf : ∀ i : Pair n, ¬ i.1 < i.2 → ∃ a, ∀ z, y z i = a)
    (ht : ∀ i : Pair n, i.1 < i.2 → Four p h v g y pub i ε) :
    ∃ (a : Announced n H F B → Fin n → Fin n → V → A → ℝ)
      (k : Announced n H F B → Pair n → V → V → Mark A L → ℝ),
      (∀ t i j u x, 0 ≤ a t i j u x) ∧ (∀ t i j u, ∑ x, a t i j u x = 1) ∧
      (∀ t i u r x, 0 ≤ k t i u r x) ∧ (∀ t i u r, ∑ x, k t i u r x = 1) ∧
      ∀ i, charge p (announced h v g y pub) v y a k i ≤ 10 * ε := by
  have H' := revealed_edges p h v g y pub ε hε hs hf ht
  choose K hK hK1 hKe using fun i => (H' i).1
  choose M hM hM1 hMe using fun i => (H' i).2.1
  choose N hN hN1 hNe using fun i => (H' i).2.2
  let a (t : Announced n H F B) (i j : Fin n) (u : V) :=
    if i < j then M (i,j) (t,u) else N (j,i) (t,u)
  let k (t : Announced n H F B) (i : Pair n) (u w : V) := K i (t,u,w)
  refine ⟨a,k,?_,?_,fun _ _ _ _ => hK _ _,fun _ _ _ _ => hK1 _ _,?_⟩
  · intro t i j u
    unfold a
    split
    · exact hM _ _
    exact hN _ _
  · intro t i j u
    unfold a
    split
    · exact hM1 _ _
    exact hN1 _ _
  intro i
  by_cases hi : i.1 < i.2
  · simp only [charge,loss,k,a,ite_eq_left hi,ite_eq_right (not_lt_of_ge hi.le),Prod.mk.eta]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hKe i) (by norm_num))
      (hMe i)) (hNe i)).trans ?_
    linarith
  simp only [charge,loss,k,ite_eq_right hi]
  exact (hKe i).trans (by linarith)

end UniversalClique.ArmRepair
