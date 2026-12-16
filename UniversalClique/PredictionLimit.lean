module

public import UniversalClique.DecoderDrift
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Uniform choice before a later disclosure budget

Use a single ultrafilter for all choices. No limit probability space
is needed. At each index there is a menu of experiments, each assigned
a natural number measuring its size. The menu and all alphabets may
depend on the index. Only the list of scores is fixed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Filter Finset
open scoped Classical

variable {ι : Type*} {S : ι → Type*} (U : Ultrafilter ι)
    (size : ∀ i, S i → ℕ) (seed : ∀ i, S i) {b : ℕ} (hb : ∀ i, size i (seed i) ≤ b)

include hb in
private theorem bounded_choice (E : ∀ i, S i → ℝ) {M δ : ℝ}
    (he : ∀ i a, 0 ≤ E i a ∧ E i a ≤ M) (hδ : 0 < δ) :
    ∃ (N : ℕ) (a : ∀ i, S i), (∀ i, size i (a i) ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ c, size i c ≤ L → E i c - E i (a i) ≤ δ := by
  by_contra h
  have jump (N : ℕ) (a : ∀ i, S i) (ha : ∀ i, size i (a i) ≤ N) :
      ∃ (L : ℕ) (c : ∀ i, S i), (∀ i, size i (c i) ≤ L) ∧
        ∀ᶠ i in U, δ < E i (c i) - E i (a i) := by
    have hn : ¬∀ L : ℕ, ∀ᶠ i in U, ∀ c, size i c ≤ L → E i c - E i (a i) ≤ δ :=
      fun H => h ⟨N,a,ha,H⟩
    obtain ⟨L,hL⟩ := not_forall.mp hn
    have ht := Ultrafilter.eventually_not.mpr hL
    let good (i : ι) (c : S i) := size i c ≤ L ∧ δ < E i c - E i (a i)
    let c := fun i => if hi : ∃ z, good i z then hi.choose else a i
    refine ⟨max L N,c,fun i => ?_,?_⟩
    · unfold c
      split
      · next hi => exact hi.choose_spec.1.trans (le_max_left _ _)
      · exact (ha i).trans (le_max_right _ _)
    filter_upwards [ht] with i hi
    push Not at hi
    have hx : ∃ z, good i z := hi
    rw [show c i = hx.choose by simp only [c,dite_eq_left hx]]
    exact hx.choose_spec.2
  have grow (m : ℕ) : ∃ (N : ℕ) (a : ∀ i, S i), (∀ i, size i (a i) ≤ N) ∧
      ∀ᶠ i in U, m * δ ≤ E i (a i) := by
    induction m with
    | zero => exact ⟨b,seed,hb,Eventually.of_forall fun i => by simpa using (he i (seed i)).1⟩
    | succ m ih =>
      obtain ⟨N,a,ha,hm⟩ := ih
      obtain ⟨L,c,hc,ht⟩ := jump N a ha
      refine ⟨L,c,hc,?_⟩
      filter_upwards [hm,ht] with i hi hj
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [hi,hj]
  obtain ⟨m,hm⟩ := exists_nat_gt (M / δ)
  obtain ⟨_,a,_,ha⟩ := grow m
  obtain ⟨i,hi⟩ := ha.exists
  exact ((div_lt_iff₀ hδ).mp hm).not_ge (hi.trans (he i (a i)).2)

include hb in
/-- Choose the coarse experiment once. After fixing *any* later bound,
the estimate holds simultaneously for all refinements within that bound.
Only refinements have to increase all the scores. -/
theorem prediction_limit {J : Type} [Fintype J] (e : ∀ i, S i → J → ℝ)
    (he : ∀ i a j, 0 ≤ e i a j ∧ e i a j ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (a : ∀ i, S i), (∀ i, size i (a i) ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ c, size i c ≤ L →
        (∀ j, e i (a i) j ≤ e i c j) →
        ∀ j, Real.sqrt (e i c j - e i (a i) j) ≤ η := by
  let E := fun i a => ∑ j, e i a j
  have H (i) (a : S i) : 0 ≤ E i a ∧ E i a ≤ (Fintype.card J : ℝ) := by
    refine ⟨sum_nonneg fun j _ => (he i a j).1,?_⟩
    simpa using (sum_le_sum (s := univ) fun j _ => (he i a j).2)
  obtain ⟨N,a,ha,h⟩ := bounded_choice U size seed hb E H (pow_pos hη 2)
  refine ⟨N,a,ha,fun L => ?_⟩
  filter_upwards [h L] with i hi
  intro c hc hmono j
  have hs := hi c hc
  unfold E at hs
  rw [← sum_sub_distrib] at hs
  refine (Real.sqrt_le_sqrt (le_trans ?_ hs)).trans_eq (Real.sqrt_sq hη.le)
  exact single_le_sum (f := fun k => e i c k - e i (a i) k)
    (fun k _ => sub_nonneg.mpr (hmono k)) (mem_univ j)

theorem atom_energy_bounds {Ω H A : Type} [Fintype Ω] (p : Ω → ℝ)
    (x : Ω → A) (h : Ω → H) (a : A) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    0 ≤ energy p (atom x a) h ∧ energy p (atom x a) h ≤ 1 := by
  refine ⟨sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _),le_trans ?_ hp1.le⟩
  refine sum_le_sum fun z _ => mul_le_of_le_one_right (hp z) ?_
  obtain ⟨hl,hu⟩ := pred_bounds p _ h hp (atom_bounds x a) z
  nlinarith

end UniversalClique.FiniteScore
