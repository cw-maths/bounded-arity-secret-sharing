module

public import UniversalClique.TrialMean
public import UniversalClique.PartitionSampling

/-!
# Sampling conditional pair tests in two disjoint banks

The permutation and the common length determine the history set and
the tested sites. Averaging over the actual history values at a fixed
pair first lets us use the uniform permutation formulas. For a cost
that ignores the history, this recovers the original ordered-pair mean.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.PartitionSampling.Template

open Finset Prefix HistoryChoice UniversalClique.Disjoint

variable {m R : ℕ} {H : Type} [Fintype H]

def selected (hm : 2 * R ≤ m) (s : Bool) (j : Context m R) :=
  (history hm s j.1).map j.2.toEmbedding

def site (j : Context m R) (i : Fin (m - 2 * R)) := j.2 (tested m R i)

theorem site_fresh (hm : 2 * R ≤ m) (s : Bool) (j : Context m R) (i : Fin (m - 2 * R)) :
    site j i ∉ selected hm s j := by
  simpa only [site, selected, mem_map_equiv, Equiv.symm_apply_apply] using fresh hm s j.1 i

theorem site_ne (j : Context m R) {i k : Fin (m - 2 * R)} (h : i ≠ k) : site j i ≠ site j k :=
  j.2.injective.ne ((tested m R).injective.ne h)

/-- Average over the actual histories at each ordered pair, then over
the pairs of tested slots and the random permutation. -/
theorem sample_test (hm : 2 * R ≤ m) (hn : 2 ≤ m - 2 * R) (s : Bool)
    (hist : Context m R → H → ℝ)
    (g : TestIndex (Context m R) H (Fin (m - 2 * R)) → ℝ) (f : Cost m)
    (he : ∀ (j : Context m R) (i k : Fin (m - 2 * R)) (hne : i ≠ k),
      (∑ a, hist j a * g (j,a,⟨(i,k),hne⟩)) = f (selected hm s j) (site j i) (site j k)) :
    (∑ t, testMass weight hist t * g t) = avg R (atLength f) := by
  let u := fun (j : Context m R) a (i k : Fin (m - 2 * R)) =>
    if h : i = k then (0 : ℝ) else g (j,a,⟨(i,k),h⟩)
  have hu := testMass_mean weight hist u
  refine Eq.trans ?_ (hu.trans ?_)
  · apply sum_congr rfl
    rintro ⟨j,a,⟨⟨i,k⟩,hne⟩⟩ _
    simp only [u, dite_eq_right hne]
  rw [← sample_pair hm hn s f]
  apply sum_congr rfl
  intro j _
  apply congrArg (weight j * ·)
  unfold pool
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  apply congrArg (· * _)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases h : i = k
  · simp [h]
  simp only [ite_eq_right h, u, dite_eq_right h]
  exact he j i k h

private theorem full_pair (hm : 2 ≤ m) (err : Fin m → Fin m → ℝ) :
    atLength (fun _ => err) 0 =
      (∑ i, ∑ k, if i = k then 0 else err i k) / ((m : ℝ) * (m - 1 : ℝ)) := by
  have h := pool_atLength (m := m) (fun _ => err) ∅ (Function.Embedding.refl (Fin m))
    (by simpa using hm) (by simp)
  rw [card_empty] at h
  rw [← h, ← mean_const (b := m) ((∑ i, ∑ k, if i = k then 0 else err i k) /
    ((m : ℝ) * (m - 1 : ℝ)))]
  apply congrArg mean
  funext π
  simp only [pool, Function.Embedding.refl_apply, Fintype.card_fin]
  apply congrArg (· / _)
  refine Fintype.sum_equiv π _ _ fun i => Fintype.sum_equiv π _ _ fun k => ?_
  simp only [Equiv.apply_eq_iff_eq]

/-- An error test on the two original sites has the same mean after
the shared permutation and the draw of one history. -/
theorem sample_error (hm : 2 * R ≤ m) (hn : 2 ≤ m - 2 * R) (hR : 0 < R) (s : Bool)
    (hist : Context m R → H → ℝ)
    (g : TestIndex (Context m R) H (Fin (m - 2 * R)) → ℝ) (err : Fin m → Fin m → ℝ)
    (he : ∀ (j : Context m R) (i k : Fin (m - 2 * R)) (hne : i ≠ k),
      (∑ a, hist j a * g (j,a,⟨(i,k),hne⟩)) = err (site j i) (site j k)) :
    (∑ t, testMass weight hist t * g t) =
      (∑ i, ∑ k, if i = k then 0 else err i k) / ((m : ℝ) * (m - 1 : ℝ)) := by
  rw [sample_test hm hn s hist g (fun _ => err) he,
    ← full_pair (by omega) err]
  let f : Cost m := fun _ => err
  have hu (r : ℕ) (hr : r ∈ range R) : atLength f r = atLength f 0 := by
    have hr' := mem_range.mp hr
    have hsize : r + 2 ≤ m := by omega
    let i : Fin m := ⟨r, by omega⟩
    let k : Fin m := ⟨r + 1, by omega⟩
    have h := pair_atLength f ∅ i k (by simp) (by simp) (by simp [i,k])
    rw [card_empty] at h
    rw [atLength, dite_eq_left hsize]
    exact h
  unfold avg
  rw [sum_congr rfl hu, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

end UniversalClique.PartitionSampling.Template
