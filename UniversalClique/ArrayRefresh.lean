module

public import UniversalClique.ArrayArms
public import UniversalClique.ArrayPosterior
public import UniversalClique.SideLocality

/-!
# Resampling an arm facing the history

Orient an incident edge with the neighbour first. If this neighbour
belongs to the history, only the first arm can be observed there.
Condition on that arm when averaging the opposite one. On all other
edges resampling is unconditional, including the constant diagonal.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy HistoryChain
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (v₀ : Fin m → V) (S : Finset (Fin m))

private def orient (k i : Fin m) (x : A × A × L) : A × A × L :=
  if k < i then x else (x.2.1, x.1, x.2.2)

private theorem reorient (k i : Fin m) (hne : i ≠ k) (v : Fin m → V) (g : A × A × L → ℝ) :
    (∑ x, b.edges v (min k i,max k i) x * g x) =
    ∑ x, b.oriented k i (v k) (v i) x * g (orient k i x) := by
  have hs : Function.Involutive (orient (A := A) (L := L) k i) := by
    intro x
    by_cases h : k < i <;> simp [orient,h]
  symm
  refine Fintype.sum_equiv (Equiv.mk _ _ hs hs) _ _ fun x => ?_
  change _ = b.edges v (min k i,max k i) (orient k i x) * g (orient k i x)
  rcases lt_or_gt_of_ne hne with h|h
  · simp [edges,oriented,orient,h.not_gt,min_eq_right h.le,max_eq_left h.le]
  · simp [edges,oriented,orient,h,min_eq_left h.le,max_eq_right h.le]

private def replace (k i : Fin m) (v : Fin m → V) (y : Fin m × Fin m → A × A × L)
    (x : A × A × L) :=
  b.draw v (Function.update y (min k i,max k i) (orient k i x))

private theorem replaced_near (k i : Fin m) (hne : i ≠ k) (v : Fin m → V)
    (y : Fin m × Fin m → A × A × L) (x : A × A × L) :
    ((b.replace k i v y x).1 k).2 i = x.1 := by
  rcases lt_or_gt_of_ne hne with h|h <;>
    simp [replace,draw,orient,h,h.not_gt,min_eq_right h.le,max_eq_left h.le,
      min_eq_left h.le,max_eq_right h.le]

private theorem replaced_far (k i : Fin m) (hne : i ≠ k) (v : Fin m → V)
    (y : Fin m × Fin m → A × A × L) (x : A × A × L) :
    (b.replace k i v y x).1 i = (v i, Function.update ((b.draw v y).1 i).2 k x.2.1) := by
  have h := congrArg Prod.fst
    (b.update_increment ∅ i k (notMem_empty _) hne v y (orient k i x))
  rw [min_comm,max_comm] at h
  rcases lt_or_gt_of_ne hne with he|he <;>
    simpa only [records,orient,ite_eq_left he,ite_eq_right he.not_gt,replace] using! h

private theorem history_near (k i : Fin m) (hi : i ∉ S) (hne : i ≠ k)
    (v : Fin m → V) (y : Fin m × Fin m → A × A × L) (x z : A × A × L)
    (h : k ∈ S → x.1 = z.1) :
    (records m V A L).hist S (b.replace k i v y x) =
    (records m V A L).hist S (b.replace k i v y z) := by
  have hfix (T : Finset (Fin m)) (hk : k ∉ T) (hit : i ∉ T) :
      (records m V A L).hist T (b.replace k i v y x) =
      (records m V A L).hist T (b.replace k i v y z) := by
    have ht : min k i ∉ T ∧ max k i ∉ T := by
      rcases le_total k i with h|h
      · simpa [min_eq_left h,max_eq_right h] using And.intro hk hit
      · simpa [min_eq_right h,max_eq_left h] using And.intro hit hk
    unfold replace
    rw [b.untouched T _ _ ht.1 ht.2, b.untouched T _ _ ht.1 ht.2]
  by_cases hk : k ∈ S
  · have hit : i ∉ S.erase k := fun h => hi (mem_of_mem_erase h)
    have he : (records m V A L).inc (S.erase k) k (b.replace k i v y x) =
        (records m V A L).inc (S.erase k) k (b.replace k i v y z) := by
      unfold replace
      rw [b.update_increment _ _ _ hit hne.symm, b.update_increment _ _ _ hit hne.symm]
      by_cases hki : k < i <;> simp [orient,hki,h hk]
    have h' := (single (S.erase k) k (notMem_erase _ _) _ _).mpr
      ⟨hfix _ (notMem_erase _ _) hit,he⟩
    rwa [insert_erase hk] at h'
  · exact hfix S hk hi

private theorem condition_arm (i k : Fin m) (hi : i ∉ S) (hne : i ≠ k)
    (a : History m V A L) (ha : 0 < marginal b.law ((records m V A L).hist S) a)
    (v : Fin m → V) (y : Fin m × Fin m → A × A × L) (F : A → ℝ) :
    let W := b.oriented k i (v k) (v i)
    let H := fun z => (records m V A L).hist S (b.replace k i v y z)
    (∑ z, W z * (if H z = a then F z.2.1 else 0)) =
      ∑ z, W z * (if H z = a then ∑ x, b.posterior v₀ S i a (v i) k x * F x else 0) := by
  intro W H
  let init := y (min k i,max k i)
  by_cases hk : k ∈ S
  · have he (z : A × A × L) : H z = H (z.1,init.2) :=
      b.history_near S k i hi hne v y _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simp only [he, Fintype.sum_prod_type]
    by_cases ht : H (t,init.2) = a
    · have hv : summary v₀ a k = v k := by
        rw [← ht]
        simp [H,summary,records,hk,replace,draw]
      have hx : ((a.1 k).map (fun z => z.2 i)).getD b.dummy = t := by
        rw [← ht]
        simp [H,records,hk,b.replaced_near k i hne]
      have hpos := b.exposed_pos v₀ S i hi a ha k hk
      rw [hv,hx] at hpos
      simp only [ite_eq_left ht, W, posterior, ite_eq_left hk, hv, hx, ← sum_mul,
        b.oriented_left k i hne.symm]
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_assoc,mul_div_cancel₀ _ hpos.ne']
    · simp [ht]
  · have he (z : A × A × L) : H z = H init :=
      b.history_near S k i hi hne v y _ _ (fun h => (hk h).elim)
    simp only [he]
    by_cases ht : H init = a
    · have hn : ∑ z, W z = 1 := by
        simpa only [mul_one,W,b.oriented_first k i hne.symm,b.p_sum] using
          (marginal_sum W Prod.fst (fun _ => 1)).symm
      simp only [ite_eq_left ht, ← sum_mul, hn, one_mul, posterior,
        ite_eq_right hk, armLaw, ite_eq_right hne]
      rw [← marginal_sum W (fun z => z.2.1) F]
      rw [show marginal W (fun z => z.2.1) = _ from b.oriented_second k i hne.symm (v k) (v i)]
    · simp [ht]

/-- The posterior kernel refreshes any one coordinate, holding every
other coordinate and the vertex fixed. -/
theorem refresh_site (i : Fin m) (hi : i ∉ S) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist S) a)
    (k : Fin m) (g : Site m V A → ℝ) :
    let q := (records m V A L).one b.law S i a
    (∑ w, q w * g w.1) = ∑ w, q w * ∑ x, b.posterior v₀ S i a w.1.1 k x *
      g (w.1.1, Function.update w.1.2 k x) := by
  intro q
  unfold q HistoryChain.Records.one
  rw [given_test, given_test]
  apply congrArg (· / _)
  rw [b.law_test,b.law_test]
  refine sum_congr rfl fun v _ => congrArg (b.vertices v * ·) ?_
  by_cases hne : i = k
  · subst k
    refine sum_congr rfl fun y _ => congrArg ((∏ j, b.edges v j (y j)) * ·) ?_
    have he : Function.update ((b.draw v y).1 i).2 i b.dummy = ((b.draw v y).1 i).2 := by
      have hself : ((b.draw v y).1 i).2 i = b.dummy := by simp [draw]
      rw [← hself, Function.update_eq_self]
    split
    · simp only [records,posterior,ite_eq_right hi,armLaw,ite_true,ite_mul,zero_mul,one_mul,
        sum_ite_eq,mem_univ,he]
    rfl
  conv_lhs => rw [resample (b.edges v) (fun _ => b.e_sum _ _ _) (min k i,max k i)]
  conv_rhs => rw [resample (b.edges v) (fun _ => b.e_sum _ _ _) (min k i,max k i)]
  refine sum_congr rfl fun y _ => congrArg ((∏ j, b.edges v j (y j)) * ·) ?_
  rw [b.reorient k i hne, b.reorient k i hne]
  have h := b.condition_arm v₀ S i k hi hne a ha v y
    (fun x => g (v i, Function.update ((b.draw v y).1 i).2 k x))
  have hf (z : A × A × L) :
      ((records m V A L).inc S i
        (b.draw v (Function.update y (min k i,max k i) (orient k i z)))).1 =
        (v i, Function.update ((b.draw v y).1 i).2 k z.2.1) :=
    b.replaced_far k i hne v y z
  simp only [hf, Function.update_idem]
  exact h

end UniversalClique.ArrayModel.Kernels
