module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Packing and the last inference in the quadratic information budget

For fixed t ≥ 3, graphs of integer quadratics on the first t natural numbers
give m³ blocks on only t (1 + t + t²) m sites. Any two different graphs
intersect in at most two sites. This gives a direct construction for the
packing step of (6) without a greedy algorithm or a choice of finite field.

The last theorem takes the per-packing quadratic inequality as a hypothesis.
Its probabilistic derivation is separate.
-/

@[expose] public section

namespace UniversalClique.Packing

open Finset

/-- A collection of t-sets with intersections of distinct members of size at most two. -/
def IsPacking {n : ℕ} (t : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ U ∈ P, U.card = t) ∧ (∀ U ∈ P, ∀ V ∈ P, U ≠ V → (U ∩ V).card ≤ 2)

private theorem three_values {a b c d e f x y z : ℤ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a + b*x + c*x*x = d + e*x + f*x*x)
    (hy : a + b*y + c*y*y = d + e*y + f*y*y)
    (hz : a + b*z + c*z*z = d + e*z + f*z*z) :
    a = d ∧ b = e ∧ c = f := by
  have s : b - e + (c - f) * (x + y) = 0 := by
    apply (mul_eq_zero.mp (show (x - y) * (b - e + (c - f) * (x + y)) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  have r : b - e + (c - f) * (x + z) = 0 := by
    apply (mul_eq_zero.mp (show (x - z) * (b - e + (c - f) * (x + z)) = 0 by
      linear_combination hx - hz)).resolve_left (sub_ne_zero.mpr hxz)
  have hc : c - f = 0 :=
    (mul_eq_zero.mp (show (y - z) * (c - f) = 0 by
      linear_combination s - r)).resolve_left (sub_ne_zero.mpr hyz)
  have hb : b - e = 0 := by simpa only [hc, zero_mul, add_zero] using s
  refine ⟨?_, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩
  simpa only [sub_eq_zero.mp hc, sub_eq_zero.mp hb, add_left_inj] using hx

private abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

private abbrev Grid (t m : ℕ) := Fin t × Fin (m + m*t + m*t*t)

private def value {t m : ℕ} (p : Triple m) (x : Fin t) : Fin (m + m*t + m*t*t) :=
  ⟨p.1.val + p.2.1.val * x.val + p.2.2.val * x.val * x.val,
    Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_of_lt_of_le p.1.isLt (Nat.mul_le_mul p.2.1.isLt.le x.isLt.le))
      (Nat.mul_le_mul (Nat.mul_le_mul p.2.2.isLt.le x.isLt.le) x.isLt.le)⟩

private def graph {t m : ℕ} (p : Triple m) : Finset (Grid t m) :=
  univ.map ⟨fun x => (x, value p x), fun _ _ h => congrArg Prod.fst h⟩

private theorem graph_card {t m : ℕ} (p : Triple m) :
    (graph (t := t) p).card = t := by
  simp [graph]

private theorem graph_overlap {t m : ℕ} {p q : Triple m} (hne : p ≠ q) :
    (graph (t := t) p ∩ graph q).card ≤ 2 := by
  by_contra! h
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.mp h
  have point {s : Triple m} {r : Grid t m} (hr : r ∈ graph s) :
      (r.1, value s r.1) = r := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hr
    rfl
  have distinct {r s : Grid t m} (hr : r ∈ graph p ∩ graph q)
      (hs : s ∈ graph p ∩ graph q) (hrs : r ≠ s) : (r.1.val : ℤ) ≠ s.1.val := by
    intro heq
    have e : r.1 = s.1 := Fin.ext (by exact_mod_cast heq)
    apply hrs
    exact (point (mem_inter.mp hr).1).symm.trans
      ((congrArg (fun i => (i, value p i)) e).trans (point (mem_inter.mp hs).1))
  have eval {r : Grid t m} (hr : r ∈ graph p ∩ graph q) :
      (p.1.val : ℤ) + p.2.1.val * (r.1.val : ℤ) + p.2.2.val * (r.1.val : ℤ) * r.1.val =
        q.1.val + q.2.1.val * (r.1.val : ℤ) + q.2.2.val * (r.1.val : ℤ) * r.1.val := by
    obtain ⟨hp, hq⟩ := mem_inter.mp hr
    have e : (value p r.1).val = (value q r.1).val :=
      congrArg (fun z : Grid t m => z.2.val) ((point hp).trans (point hq).symm)
    dsimp only [value] at e
    exact_mod_cast e
  obtain ⟨ha, hb, hc⟩ := three_values (distinct hu hv huv) (distinct hu hw huw)
    (distinct hv hw hvw) (eval hu) (eval hv) (eval hw)
  apply hne
  exact Prod.ext (Fin.ext (by exact_mod_cast ha))
    (Prod.ext (Fin.ext (by exact_mod_cast hb)) (Fin.ext (by exact_mod_cast hc)))

/-- An explicit cubic packing on a grid, relabeled by an equivalence with a finite interval. -/
theorem exists_cubic_packing {t : ℕ} (ht : 3 ≤ t) (m : ℕ) :
    ∃ P : Finset (Finset (Fin (t * (1 + t + t^2) * m))),
      IsPacking t P ∧ P.card = m ^ 3 := by
  let e : Grid t m ≃ Fin (t * (1 + t + t^2) * m) :=
    Fintype.equivFinOfCardEq (by
      simp only [Grid, Fintype.card_prod, Fintype.card_fin]
      ring)
  let block := fun p : Triple m => (graph (t := t) p).map e.toEmbedding
  have size (p : Triple m) : (block p).card = t :=
    (card_map _).trans (graph_card p)
  have overlap (p q : Triple m) (hpq : p ≠ q) : (block p ∩ block q).card ≤ 2 := by
    unfold block
    rw [← map_inter, card_map]
    exact graph_overlap hpq
  have inj : Function.Injective block := by
    intro p q eq
    by_contra ne
    have h := overlap p q ne
    rw [eq, inter_self, size] at h
    omega
  refine ⟨univ.image block, ⟨?_, ?_⟩, ?_⟩
  · intro U hU
    obtain ⟨p, _, rfl⟩ := mem_image.mp hU
    exact size p
  · intro U hU V hV hne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hU
    obtain ⟨q, _, rfl⟩ := mem_image.mp hV
    exact overlap p q (fun h => hne (congrArg block h))
  · rw [card_image_of_injective _ inj, card_univ]
    simp only [Triple, Fintype.card_prod, Fintype.card_fin]
    ring

/-- If every t-set has the same nonnegative cost δ and every packing on n
sites costs at most C n², then the cost vanishes. Only the size sequence
of the preceding construction is needed. -/
theorem zero_of_quadratic_budget {t : ℕ} (ht : 3 ≤ t) {C δ : ℝ}
    (hδ : 0 ≤ δ)
    (budget : ∀ (n : ℕ) (P : Finset (Finset (Fin n))), IsPacking t P →
      (P.card : ℝ) * δ ≤ C * (n : ℝ)^2) : δ = 0 := by
  by_contra hne
  have pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
  let k := t * (1 + t + t^2)
  obtain ⟨r, hr⟩ := exists_nat_gt (C * (k : ℝ)^2 / δ)
  let m := r + 1
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hb : C * (k : ℝ)^2 < m * δ :=
    (div_lt_iff₀ pos).mp (hr.trans (Nat.cast_lt.mpr (Nat.lt_succ_self r)))
  obtain ⟨P, hP, hcard⟩ := exists_cubic_packing ht m
  have h : (P.card : ℝ) * δ ≤ C * ((k * m : ℕ) : ℝ)^2 := budget _ P hP
  rw [hcard, Nat.cast_pow, Nat.cast_mul] at h
  apply (not_lt_of_ge h)
  calc
    _ = (C * (k : ℝ)^2) * (m : ℝ)^2 := by ring
    _ < ((m : ℝ) * δ) * (m : ℝ)^2 := mul_lt_mul_of_pos_right hb (pow_pos hm 2)
    _ = _ := by ring

/-- The common nonnegative gap in (6) vanishes. The equality hypothesis
can be instantiated with exchangeability of the gaps. -/
theorem zero_of_packing_sum {t : ℕ} (ht : 3 ≤ t) {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (gap : ∀ n, Finset (Fin n) → ℝ)
    (common : ∀ n U, U.card = t → gap n U = δ)
    (budget : ∀ (n : ℕ) (P : Finset (Finset (Fin n))), IsPacking t P →
      (∑ U ∈ P, gap n U) ≤ C * (n.choose 2 : ℝ)) : δ = 0 := by
  apply zero_of_quadratic_budget (C := C) ht hδ
  intro n P hP
  calc
    _ = ∑ _U ∈ P, δ := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ U ∈ P, gap n U := sum_congr rfl fun U hU => (common n U (hP.1 U hU)).symm
    _ ≤ C * (n.choose 2 : ℝ) := budget n P hP
    _ ≤ C * (n : ℝ)^2 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow n 2) hC

end UniversalClique.Packing
