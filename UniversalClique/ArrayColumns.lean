module

public import UniversalClique.ArrayBlocks
public import UniversalClique.ArrayConditional
public import UniversalClique.BankKernel

/-!
# Independent reference columns conditional on the history vertices

A column records the arms pointing from the selected history sites
toward one tested site. Inactive slots hold the fixed dummy arm.
Each active entry sees its own edge. Its distribution depends only on
the vertex in the history. Thus the product law for all entries
continues to hold after forgetting the other vertices.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy HistoryChain
open scoped Classical

variable {m : ℕ} {V A L I F : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (v₀ : Fin m → V) (S : Finset (Fin m))
  (tested : I ↪ Fin m) (bank : F ↪ Fin m)

def summary (v₀ : Fin m → V) (h : History m V A L) (j : Fin m) : V :=
  ((h.1 j).map Prod.fst).getD (v₀ j)

def column (i : I) (h : History m V A L) (f : F) : A :=
  ((h.1 (bank f)).map (fun z => z.2 (tested i))).getD b.dummy

def columnProb (i : I) (t : Fin m → V) (f : F) (a : A) : ℝ :=
  if bank f ∈ S then b.p (bank f) (tested i) (t (bank f)) a
  else if b.dummy = a then 1 else 0

theorem summary_draw (v : Fin m → V) (y : Fin m × Fin m → A × A × L) :
    summary v₀ ((records m V A L).hist S (b.draw v y)) = keepVertices v₀ S v := by
  funext j
  by_cases h : j ∈ S <;> simp [summary, records, draw, keepVertices, h]

private def key (d : I × F) : Fin m × Fin m :=
  (min (bank d.2) (tested d.1), max (bank d.2) (tested d.1))

private theorem key_inj (hdis : ∀ i f, tested i ≠ bank f) :
    Function.Injective (key tested bank) := by
  rintro ⟨i,f⟩ ⟨k,g⟩ h
  change (min (bank f) (tested i), max (bank f) (tested i)) =
    (min (bank g) (tested k), max (bank g) (tested k)) at h
  rcases lt_or_gt_of_ne (hdis i f) with hi | hi <;>
    rcases lt_or_gt_of_ne (hdis k g) with hk | hk
  · simp only [min_eq_right hi.le, max_eq_left hi.le, min_eq_right hk.le, max_eq_left hk.le,
      Prod.mk.injEq] at h
    exact Prod.ext (tested.injective h.1) (bank.injective h.2)
  · simp only [min_eq_right hi.le, max_eq_left hi.le, min_eq_left hk.le, max_eq_right hk.le,
      Prod.mk.injEq] at h
    exact (hdis i g h.1).elim
  · simp only [min_eq_left hi.le, max_eq_right hi.le, min_eq_right hk.le, max_eq_left hk.le,
      Prod.mk.injEq] at h
    exact (hdis k f h.1.symm).elim
  · simp only [min_eq_left hi.le, max_eq_right hi.le, min_eq_left hk.le, max_eq_right hk.le,
      Prod.mk.injEq] at h
    exact Prod.ext (tested.injective h.2) (bank.injective h.1)

private def entry (d : I × F) (z : A × A × L) : A :=
  if bank d.2 ∈ S then
    if bank d.2 < tested d.1 then z.1 else z.2.1
  else b.dummy

private theorem column_draw (hdis : ∀ i f, tested i ≠ bank f) (v : Fin m → V)
    (y : Fin m × Fin m → A × A × L) (i : I) (f : F) :
    b.column tested bank i ((records m V A L).hist S (b.draw v y)) f =
      b.entry S tested bank (i,f) (y (key tested bank (i,f))) := by
  by_cases h : bank f ∈ S
  · rcases lt_or_gt_of_ne (hdis i f) with hi|hi
    · simp [column, records, h, draw, entry, key, min_eq_right hi.le, max_eq_left hi.le, hi,
        not_lt_of_ge hi.le]
    · simp [column, records, h, draw, entry, key, min_eq_left hi.le, max_eq_right hi.le, hi]
  · simp [column, records, h, entry]

private theorem entry_law (hdis : ∀ i f, tested i ≠ bank f) (v : Fin m → V)
    (d : I × F) (a : A) :
    marginal (b.edges v (key tested bank d)) (b.entry S tested bank d) a =
      b.columnProb S tested bank d.1 (keepVertices v₀ S v) d.2 a := by
  rcases d with ⟨i,f⟩
  by_cases h : bank f ∈ S
  · rcases lt_or_gt_of_ne (hdis i f) with hi|hi
    · simpa [marginal, entry, key, edges, columnProb, keepVertices, h, hi, not_lt_of_ge hi.le,
        min_eq_right hi.le, max_eq_left hi.le] using
        congrFun (b.second _ _ hi (v (tested i)) (v (bank f))) a
    · simpa [marginal, entry, key, edges, columnProb, keepVertices, h, hi,
        min_eq_left hi.le, max_eq_right hi.le] using
        congrFun (b.first _ _ hi (v (bank f)) (v (tested i))) a
  · by_cases he : b.dummy = a <;> simp [entry, marginal, columnProb, h, he, edges, b.e_sum]


section

variable {E Y : Type} [Fintype E] [DecidableEq E] [Fintype Y]

private theorem coordinate (p : E → Y → ℝ) (hp : ∀ i, ∑ y, p i y = 1) (i : E) (g : Y → ℝ) :
    (∑ y : E → Y, (∏ j, p j (y j)) * g (y i)) = ∑ z, p i z * g z := by
  rw [resample p hp i (fun y => g (y i))]
  simp only [Function.update_self, ← sum_mul,
    ← Fintype.prod_sum (κ := fun _ : E => Y) p, hp, prod_const_one, one_mul]

variable [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

omit [Fintype A] [DecidableEq I] [DecidableEq F] in
private theorem point (x y : I → F → A) :
    (if x = y then (1 : ℝ) else 0) =
    ∏ d : I × F, if x d.1 d.2 = y d.1 d.2 then (1 : ℝ) else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  symm
  have he : ∃ i f, x i f ≠ y i f := by
    by_contra! he
    exact h (funext fun i => funext fun f => he i f)
  obtain ⟨i,f,hif⟩ := he
  apply prod_eq_zero (mem_univ (i,f))
  exact ite_eq_right hif

/-- Each position in a matrix reads its own coordinate of an independent
array. The resulting matrix law is the product of the pushed marginals. -/
theorem matrix_test (p : E → Y → ℝ) (hp : ∀ i, ∑ y, p i y = 1)
    (e : I × F → E) (he : Function.Injective e) (q : I × F → Y → A)
    (g : (I → F → A) → ℝ) :
    (∑ y : E → Y, (∏ j, p j (y j)) * g (fun i f => q (i,f) (y (e (i,f))))) =
    ∑ z : I → F → A, (∏ i, ∏ f, marginal (p (e (i,f))) (q (i,f)) (z i f)) * g z := by
  let t := fun (y : E → Y) i f => q (i,f) (y (e (i,f)))
  let w := fun y : E → Y => ∏ j, p j (y j)
  change (∑ y, w y * g (t y)) = _
  rw [← marginal_sum w t g]
  apply sum_congr rfl
  intro z _
  apply congrArg (· * g z)
  have hd (d d' : I × F) (hne : d ≠ d') : Disjoint ({e d} : Finset E) {e d'} := by
    simpa using he.ne hne
  have hh := VertexBlocks.independent p hp (fun d => {e d}) hd (fun d y => q d (y (e d)))
    (fun d _ _ h => congrArg (q d) (h (e d) (mem_singleton_self _)))
    (fun d a => if a = z d.1 d.2 then 1 else 0)
  calc
    marginal w t z = ∑ y, w y * (if t y = z then 1 else 0) := by
      apply sum_congr rfl
      intro y _
      by_cases h : t y = z <;> simp [h]
    _ = ∏ d : I × F, ∑ y : E → Y, w y *
        (if q d (y (e d)) = z d.1 d.2 then 1 else 0) := by
      simp only [point]
      exact hh
    _ = _ := by
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => prod_congr rfl fun f _ => ?_
      simpa only [w, marginal, mul_ite, mul_zero, mul_one] using
        coordinate p hp (e (i,f)) (fun y => if q (i,f) y = z i f then 1 else 0)

end


variable [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

theorem column_test (hdis : ∀ i f, tested i ≠ bank f)
    (v : Fin m → V) (g : (I → F → A) → ℝ) :
    (∑ y, (∏ e, b.edges v e (y e)) *
      g (fun i => b.column tested bank i ((records m V A L).hist S (b.draw v y)))) =
    ∑ z : I → F → A, (∏ i, BankKernel.near (b.columnProb S tested bank i)
      (keepVertices v₀ S v) (z i)) * g z := by
  have ht := matrix_test (b.edges v) (fun _ => b.e_sum _ _ _) (key tested bank)
    (key_inj tested bank hdis) (b.entry S tested bank) g
  simp only [b.entry_law v₀ S tested bank hdis v] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun y _ => congrArg ((∏ e, b.edges v e (y e)) * ·) ?_
  exact congrArg g (funext fun i => funext fun f => b.column_draw S tested bank hdis v y i f)

/-- Conditioning on a summary of positive mass leaves all observed
columns independent, with product laws given by their arm kernels. -/
theorem productColumns (hdis : ∀ i f, tested i ≠ bank f)
    (t : Fin m → V)
    (ht : 0 < marginal (marginal b.law ((records m V A L).hist S)) (summary v₀) t)
    (g : (I → F → A) → ℝ) :
    (∑ h, given (marginal b.law ((records m V A L).hist S)) (summary v₀) id t h *
      g (fun i => b.column tested bank i h)) =
    ∑ y : I → F → A, (∏ i, BankKernel.near (b.columnProb S tested bank i) t (y i)) * g y := by
  let ρ := marginal b.law ((records m V A L).hist S)
  let G := fun h => g (fun i => b.column tested bank i h)
  let u := ∑ y : I → F → A, (∏ i, BankKernel.near (b.columnProb S tested bank i) t (y i)) * g y
  change (∑ h, given ρ (summary v₀) id t h * G h) = u
  rw [given_test, div_eq_iff ht.ne']
  have he : u * marginal ρ (summary v₀) t =
      ∑ h, ρ h * (if summary v₀ h = t then u else 0) := by
    rw [marginal, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hm : summary v₀ h = t <;> simp [hm, mul_comm]
  rw [he]
  unfold ρ
  rw [marginal_sum, marginal_sum, law_test, law_test]
  refine sum_congr rfl fun v _ => congrArg (b.vertices v * ·) ?_
  simp only [summary_draw, id_eq]
  by_cases h : keepVertices v₀ S v = t
  · have hn := ArmProduct.prod_sum (p := b.edges) (fun _ _ => b.e_sum _ _ _) v
    simp only [ite_eq_left h, ← sum_mul, hn, one_mul]
    simpa only [h, u, G] using b.column_test v₀ S tested bank hdis v g
  · simp [h]

/-- An observed column of any possible reference history lies in the
support of its specified product law. -/
theorem column_support (hdis : ∀ i f, tested i ≠ bank f)
    (h : History m V A L) (ha : 0 < marginal b.law ((records m V A L).hist S) h) (i : I) :
    0 < BankKernel.near (b.columnProb S tested bank i) (summary v₀ h)
      (b.column tested bank i h) := by
  let ρ := marginal b.law ((records m V A L).hist S)
  have hn : ∀ w, 0 ≤ ρ w := marginal_nonneg b.law_nn _
  have ht := marginal_pos hn ha (summary v₀)
  let q := given ρ (summary v₀) id (summary v₀ h)
  have hq : 0 < q h := div_pos (marginal_pos hn ha (fun w => (summary v₀ w, w))) ht
  let g := fun y : I → F → A => if y i = b.column tested bank i h then (1 : ℝ) else 0
  have hp : 0 < ∑ w, q w * g (fun k => b.column tested bank k w) := by
    apply sum_pos'
    · intro w _
      apply mul_nonneg (given_nn _ _ hn _ _)
      unfold g
      split <;> norm_num
    · exact ⟨h,mem_univ _,by simpa [g] using hq⟩
  rw [show (∑ w, q w * g (fun k => b.column tested bank k w)) = _ from
    b.productColumns v₀ S tested bank hdis _ ht g] at hp
  apply lt_of_le_of_ne
  · apply prod_nonneg
    intro f _
    unfold columnProb
    split
    · exact b.p_nn _ _ _ _
    split <;> norm_num
  intro he
  refine hp.ne' (sum_eq_zero fun y _ => ?_)
  by_cases hsame : y i = b.column tested bank i h
  · have hz : (∏ k, BankKernel.near (b.columnProb S tested bank k) (summary v₀ h) (y k)) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hsame, ← he])
    rw [hz, zero_mul]
  · simp [g, hsame]

end UniversalClique.ArrayModel.Kernels
