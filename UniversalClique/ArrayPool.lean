module

public import UniversalClique.ArrayLaw
public import UniversalClique.SlotAverage
public import UniversalClique.PoolKernels

/-!
# The tested pool of a permuted array

Order the two output arms in the same order as the tested sites,
irrespective of the orientation used by the array. The diagonal dummy
ensures an exact match of the singleton records.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.PartitionSampling.Template

variable {m R : ℕ}

/-- Slots in the tested pool and either history bank after permutation. -/
def slotEmb (j : Context m R) : Fin (m - 2 * R) ↪ Fin m :=
  (tested m R).trans j.2.toEmbedding

def bankEmb (hm : 2 * R ≤ m) (s : Bool) (j : Context m R) : Fin R ↪ Fin m :=
  (bank hm s).trans j.2.toEmbedding

theorem slot_ne_bank (hm : 2 * R ≤ m) (s : Bool) (j : Context m R)
    (i : Fin (m - 2 * R)) (f : Fin R) : slotEmb j i ≠ bankEmb hm s j f := by
  apply j.2.injective.ne
  intro he
  have hh := congrArg Fin.val he
  cases s <;> simp [tested, bank] at hh <;> omega

end UniversalClique.PartitionSampling.Template

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy PartitionSampling PartitionSampling.Template
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L)

/-- The first arm belongs to i, including when i is the larger index. -/
def oriented (i k : Fin m) (v u : V) (x : A × A × L) : ℝ :=
  if i < k then b.e (i,k) v u x else b.e (k,i) u v (x.2.1,x.1,x.2.2)

def armLaw (i k : Fin m) (v : V) (a : A) : ℝ :=
  if i = k then (if b.dummy = a then 1 else 0) else b.p i k v a

theorem oriented_nn (i k : Fin m) (v u : V) (x : A × A × L) :
    0 ≤ b.oriented i k v u x := by
  unfold oriented
  split <;> exact b.e_nn _ _ _ _

theorem oriented_swap (i k : Fin m) (h : i ≠ k) (v u : V) (x : A × A × L) :
    b.oriented i k v u x = b.oriented k i u v (x.2.1,x.1,x.2.2) := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [oriented, h, h.not_gt]

private def exchange : (A × A × L) ≃ (A × A × L) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem oriented_first (i k : Fin m) (h : i ≠ k) (v u : V) :
    marginal (b.oriented i k v u) Prod.fst = b.p i k v := by
  rcases lt_or_gt_of_ne h with h|h
  · have eq : b.oriented i k v u = b.e (i,k) v u := by
      funext y
      exact ite_eq_left h
    rw [eq, b.first i k h]
  rw [← b.second k i h u v]
  funext a
  unfold marginal
  refine Fintype.sum_equiv exchange _ _ fun x => ?_
  simp only [oriented, ite_eq_right h.not_gt, exchange, Equiv.coe_fn_mk]
  rfl

theorem oriented_second (i k : Fin m) (h : i ≠ k) (v u : V) :
    marginal (b.oriented i k v u) (fun x => x.2.1) = b.p k i u := by
  rw [← b.oriented_first k i h.symm u v]
  funext a
  unfold marginal
  refine Fintype.sum_equiv exchange _ _ fun x => ?_
  simp only [exchange, Equiv.coe_fn_mk, b.oriented_swap i k h v u]
  rfl

theorem oriented_left (i k : Fin m) (h : i ≠ k) (v u : V) (a : A) :
    ∑ x, ∑ l, b.oriented i k v u (a,x,l) = b.p i k v a := by
  have ht := marginal_sum (b.oriented i k v u) Prod.fst (fun z => if z = a then 1 else 0)
  rw [b.oriented_first i k h, Fintype.sum_prod_type] at ht
  simpa only [mul_ite, mul_one, mul_zero, ← ite_sum_zero, Fintype.sum_prod_type,
    sum_ite_eq', mem_univ, ite_true] using ht.symm

theorem oriented_right (i k : Fin m) (h : i ≠ k) (v u : V) (x : A) :
    ∑ a, ∑ l, b.oriented i k v u (a,x,l) = b.p k i u x := by
  simp only [b.oriented_swap i k h v u]
  exact b.oriented_left k i h.symm u v x

theorem armLaw_nn (i k : Fin m) (v : V) (a : A) : 0 ≤ b.armLaw i k v a := by
  unfold armLaw
  split
  · split <;> norm_num
  · exact b.p_nn _ _ _ _

theorem armLaw_sum (i k : Fin m) (v : V) : ∑ a, b.armLaw i k v a = 1 := by
  by_cases h : i = k
  · simp [armLaw, h]
  · simp [armLaw, h, b.p_sum]

/-- Restrict the vertex and edge kernels to the permuted tested pool. -/
def pool (R : ℕ) :
    Disjoint.PoolKernels (Context m R) (Fin (m - 2 * R)) V A L where
  w j i := b.w (site j i)
  p j i v k := b.armLaw (site j i) (site j k) v
  edge j i k := b.oriented (site j i) (site j k)
  w_nn _ _ := b.w_nn _
  w_sum _ _ := b.w_sum _
  p_nn _ _ _ _ := b.armLaw_nn _ _ _
  p_sum _ _ _ _ := b.armLaw_sum _ _ _
  edge_nn _ _ _ _ := b.oriented_nn _ _
  first j i k h v u := by
    rw [b.oriented_first _ _ (site_ne j h)]
    funext a
    simp [armLaw, site_ne j h]
  second j i k h v u := by
    rw [b.oriented_second _ _ (site_ne j h)]
    funext a
    simp [armLaw, site_ne j h.symm]

end UniversalClique.ArrayModel.Kernels
