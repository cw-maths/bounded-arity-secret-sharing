module

public import UniversalClique.ArrayConditional

/-!
# Outside arms after conditioning on a history

Resample one edge joining two sites outside the history. This affects
neither that history nor any of the other arms at the first endpoint.
No-signalling then allows averaging over this arm using only the first
vertex. Iterate across the outside sites to obtain the whole product law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open RelativeEntropy HistoryChain Finset
open scoped Classical

/-- Independent resampling given the vertex implies the conditional
product identity, even for a record with additional fields. -/
theorem arms_of_resampling {X V A I : Type} [Fintype X] [Fintype V] [Fintype A] [Fintype I]
    (p : X → ℝ) (v : X → V) (a : I → X → A) (q : I → V → A → ℝ)
    (h : ∀ (i : I) (g : V → A → ℝ) (f : X → ℝ),
      (∀ x y, v x = v y → (∀ k, k ≠ i → a k x = a k y) → f x = f y) →
      (∑ x, p x * (g (v x) (a i x) * f x)) =
        ∑ x, p x * ((∑ b, q i (v x) b * g (v x) b) * f x)) :
    ArmsGivenVertex p v a := by
  have hc (i : I) (z : V) (hz : marginal p v z ≠ 0) (b : A) :
      (Endpoint.mk id v (a i)).cond p z b = q i z b := by
    change marginal p (fun x => (v x, a i x)) (z,b) / marginal p v z = _
    rw [div_eq_iff hz, mul_comm]
    have hs := h i (fun _ t => if t = b then 1 else 0) (fun x => if v x = z then 1 else 0)
      (fun _ _ hv _ => by rw [hv])
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hs
    unfold marginal
    rw [sum_mul]
    refine Eq.trans ?_ (hs.trans ?_)
    · refine sum_congr rfl fun x _ => ?_
      by_cases hv : v x = z <;> by_cases ha : a i x = b <;> simp [hv, ha]
    · refine sum_congr rfl fun x _ => ?_
      by_cases hv : v x = z <;> simp [hv]
  intro g
  let Q := fun i z => ∑ b, q i z b * g i z b
  have factor (s : Finset I) (u : V → ℝ) :
      (∑ x, p x * ((∏ i ∈ s, g i (v x) (a i x)) * u (v x))) =
        ∑ x, p x * ((∏ i ∈ s, Q i (v x)) * u (v x)) := by
    induction s using Finset.induction_on generalizing u with
    | empty => simp
    | @insert i s hi ih =>
      simp only [prod_insert hi, mul_assoc]
      rw [h i (g i) (fun x => (∏ k ∈ s, g k (v x) (a k x)) * u (v x)) (by
        intro x y hv ha
        rw [hv]
        exact congrArg (· * u (v y)) (prod_congr rfl fun k hk => by
          rw [ha k (fun hki => hi (hki ▸ hk))]))]
      simpa only [Q, mul_left_comm, mul_assoc, mul_comm] using
        ih (fun z => Q i z * u z)
  have hf := factor univ (fun _ => 1)
  simp only [mul_one] at hf
  rw [hf, ← marginal_sum p v (fun z => ∏ i, Q i z)]
  apply sum_congr rfl
  intro z _
  by_cases hz : marginal p v z = 0
  · simp [hz]
  simp only [hc _ z hz, Q]

namespace Kernels

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L)

theorem untouched (S : Finset (Fin m)) (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S)
    (v : Fin m → V) (y : Fin m × Fin m → A × A × L) (x : A × A × L) :
    (records m V A L).hist S (b.draw v (Function.update y (i,k) x)) =
      (records m V A L).hist S (b.draw v y) := by
  rw [hist_eq]
  constructor
  · intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    have hjk : j ≠ k := fun e => hk (e ▸ hj)
    refine Prod.ext ?_ ?_
    · rfl
    funext l
    have he : (j,l) ≠ (i,k) := by simp [hji]
    have he' : (l,j) ≠ (i,k) := by simp [hjk]
    simp only [draw, Function.update_of_ne he, Function.update_of_ne he']
  · intro j hj l hl _
    have hmin : min j l ∈ S := by cases min_choice j l with
      | inl h => rwa [h]
      | inr h => rwa [h]
    have he : (min j l, max j l) ≠ (i,k) :=
      fun e => hi (by rw [← (show min j l = i from congrArg Prod.fst e)]; exact hmin)
    simp only [draw, label, Function.update_of_ne he]

/-- The arm at i obtained by refreshing the edge ik has the same
prescribed marginal in either orientation. -/
theorem resampled_arm (i k : Fin m) (hne : i ≠ k) (v : Fin m → V)
    (y : Fin m × Fin m → A × A × L) (f : A → ℝ) :
    let t := (min i k, max i k)
    (∑ x, b.edges v t x * f (((b.draw v (Function.update y t x)).1 i).2 k)) =
      ∑ a, b.p i k (v i) a * f a := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [min_eq_left h.le, max_eq_right h.le, draw, h, ite_true,
      Function.update_self, edges]
    rw [← b.first i k h (v i) (v k), marginal_sum]
  · simp only [min_eq_right h.le, max_eq_left h.le, draw, h, h.not_gt, ite_false, ite_true,
      Function.update_self, edges]
    rw [← b.second k i h (v k) (v i), marginal_sum]

/-- Update a fresh outside arm without changing the history or the other
arms at i. The test f can depend on the vertex and all the other arms. -/
theorem refresh (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S)
    (a : History m V A L) (k : ↥(insert i S)ᶜ) (g : V → A → ℝ)
    (f : Increment m V A L → ℝ)
    (hf : ∀ x y : Increment m V A L, x.1.1 = y.1.1 →
      (∀ l : ↥(insert i S)ᶜ, l ≠ k → x.1.2 l = y.1.2 l) → f x = f y) :
    let p := (records m V A L).one b.law S i a
    (∑ x, p x * (g x.1.1 (x.1.2 k) * f x)) =
      ∑ x, p x * ((∑ u, b.p i k x.1.1 u * g x.1.1 u) * f x) := by
  intro p
  have hki : (k : Fin m) ≠ i := fun e => mem_compl.mp k.property (mem_insert.mpr (.inl e))
  have hk : (k : Fin m) ∉ S := fun h => mem_compl.mp k.property (mem_insert_of_mem h)
  let t := (min i (k : Fin m), max i (k : Fin m))
  have ht : t.1 ∉ S ∧ t.2 ∉ S := by
    rcases lt_or_gt_of_ne hki with h | h
    · simpa [t, min_eq_right h.le, max_eq_left h.le] using And.intro hk hi
    · simpa [t, min_eq_left h.le, max_eq_right h.le] using And.intro hi hk
  unfold p HistoryChain.Records.one
  rw [given_test, given_test]
  apply congrArg (· / _)
  rw [b.law_test, b.law_test]
  refine sum_congr rfl fun v _ => congrArg (b.vertices v * ·) ?_
  conv_lhs => rw [resample (b.edges v) (fun _ => b.e_sum _ _ _) t]
  refine sum_congr rfl fun y _ => congrArg ((∏ j, b.edges v j (y j)) * ·) ?_
  have fix (x : A × A × L) :
      f ((records m V A L).inc S i (b.draw v (Function.update y t x))) =
        f ((records m V A L).inc S i (b.draw v y)) := by
    refine hf _ _ ?_ ?_
    · rfl
    intro l hl
    have hne : (l : Fin m) ≠ k := fun e => hl (Subtype.ext e)
    have h₁ : (i,(l : Fin m)) ≠ t := by
      rcases lt_or_gt_of_ne hki with h | h
      · simp [t, min_eq_right h.le, hki.symm]
      · simp [t, max_eq_right h.le, hne]
    have h₂ : ((l : Fin m),i) ≠ t := by
      rcases lt_or_gt_of_ne hki with h | h
      · simp [t, min_eq_right h.le, hne]
      · simp [t, max_eq_right h.le, hki.symm]
    simp only [records, draw, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hh (x : A × A × L) :
      (records m V A L).hist S (b.draw v (Function.update y t x)) =
        (records m V A L).hist S (b.draw v y) :=
    b.untouched S t.1 t.2 ht.1 ht.2 v y x
  simp only [hh, fix]
  split
  · simp only [← mul_assoc, ← sum_mul]
    exact congrArg (· * _) (b.resampled_arm i k hki.symm v y (g (v i)))
  · simp

/-- The arm hypothesis in the record estimates, valid at every history. -/
theorem arms (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) (a : History m V A L) :
    ArmsGivenVertex ((records m V A L).one b.law S i a)
      ((records m V A L).vertex S i)
      (fun j : ↥(insert i S)ᶜ => (records m V A L).arm S i j) :=
  arms_of_resampling _ _ _ (fun j => b.p i j) (b.refresh S i hi a)

end Kernels
end UniversalClique.ArrayModel
