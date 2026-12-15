module

public import UniversalClique.ArrayArms
public import UniversalClique.ArrayPool
public import UniversalClique.ArrayVertices
public import UniversalClique.IndependentColumns
public import UniversalClique.TaggedPair

/-!
# The labelled edge between two fresh sites

Resampling the tested edge leaves the history unchanged. Integrating
out that edge gives a function of the fresh vertices alone. They retain
their original product law after observing a supported history.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open RelativeEntropy HistoryChain Finset
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (S : Finset (Fin m)) (i k : Fin m)
  (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
  (a : History m V A L)
  (ha : 0 < marginal b.law ((records m V A L).hist S) a)

private def swapArms : (A × A × L) ≃ (A × A × L) where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

include hi hk hne

private theorem fresh_edge (f : V → V → A × A × L → ℝ)
    (v : Fin m → V) (y : Fin m × Fin m → A × A × L) :
    (∑ t, b.edges v (min i k, max i k) t *
      (let z := b.draw v (Function.update y (min i k, max i k) t)
       if (records m V A L).hist S z = a then
         f (v i) (v k) ((z.1 i).2 k, (z.1 k).2 i, label i k z) else 0)) =
    if (records m V A L).hist S (b.draw v y) = a then
      ∑ t, b.oriented i k (v i) (v k) t * f (v i) (v k) t else 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [min_eq_left h.le, max_eq_right h.le, b.untouched S i k hi hk]
    by_cases he : (records m V A L).hist S (b.draw v y) = a
    · simp [edges, draw, label, min_eq_left h.le, max_eq_right h.le,
        oriented, h, h.not_gt]
    · simp only [ite_eq_right he, mul_zero, sum_const_zero]
  · simp only [min_eq_right h.le, max_eq_left h.le, b.untouched S k i hk hi]
    by_cases he : (records m V A L).hist S (b.draw v y) = a
    · simp only [ite_eq_left he]
      refine Fintype.sum_equiv swapArms _ _ fun t => ?_
      simp [edges, draw, label, min_eq_right h.le, max_eq_left h.le,
        oriented, h, h.not_gt, swapArms]
    · simp only [ite_eq_right he, mul_zero, sum_const_zero]

include ha

theorem edge_given (f : V → V → A × A × L → ℝ) :
    (∑ z, (records m V A L).two b.law S i k a z *
      f z.1.1.1 z.2.1.1.1 (z.1.1.2 k, z.2.1.1.2 i, z.2.2)) =
    ∑ v, ∑ u, ∑ t, b.w i v * b.w k u * b.oriented i k v u t * f v u t := by
  let G := fun v u => ∑ t, b.oriented i k v u t * f v u t
  let z := (records m V A L).joint S i k
  have he := b.fresh_test S a ha z (fun x => G x.1.1.1 x.2.1.1.1)
    (fun v => G (v i) (v k)) (fun _ => rfl)
    (fun _ _ h => by rw [h _ hi,h _ hk])
  refine Eq.trans ?_ (he.trans ?_)
  · rw [Records.two, given_test, given_test, b.law_test, b.law_test]
    apply congrArg (· / marginal b.law ((records m V A L).hist S) a)
    refine sum_congr rfl fun v _ => congrArg (b.vertices v * ·) ?_
    rw [resample (b.edges v) (fun _ => b.e_sum _ _ _) (min i k,max i k)]
    refine sum_congr rfl fun y _ => congrArg ((∏ e, b.edges v e (y e)) * ·) ?_
    simpa [z, G, Records.joint, records, draw] using b.fresh_edge S i k hi hk hne a f v y
  · have hp := IndependentColumns.pair b.w_sum hne (fun t => G t.1 t.2)
    rw [Fintype.sum_prod_type] at hp
    simpa only [vertices, G, mul_sum, mul_assoc] using hp

theorem tagged_edge :
    TaggedPair.Edge ((records m V A L).two b.law S i k a) Prod.fst (fun z => z.2.1)
      (fun z => z.2.2) (fun w => (w.1.1,w.1.2 k)) (fun w => (w.1.1,w.1.2 i))
      (b.w i) (b.w k) (b.oriented i k) := by
  intro f g h
  exact b.edge_given S i k hi hk hne a ha
    (fun v u t => f (v,t.1) * g (u,t.2.1) * h t.2.2)

end UniversalClique.ArrayModel.Kernels
