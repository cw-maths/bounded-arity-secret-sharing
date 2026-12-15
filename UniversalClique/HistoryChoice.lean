module

public import UniversalClique.Prefix
public import UniversalClique.KLPacking
public import UniversalClique.ClippingLoss

/-!
# A common history cutoff

Section 1, Steps 1 and 2. All divergence profiles in this module can
already be summed over the two branches. A single cutoff works for the
three averages, including the cost of resampling the tested pair.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChoice

open Finset Prefix

/-- First difference of the mean divergence of the history. -/
def step (d : ℕ → ℝ) (r : ℕ) := d (r + 1) - d r

/-- Draw the history length uniformly from 0 through R - 1. -/
def avg (R : ℕ) (f : ℕ → ℝ) := (∑ r ∈ range R, f r) / (R : ℝ)

/-- The half-open interval already suffices, giving 8C in place of 12C. -/
theorem cutoff {R₀ : ℕ} (hR : 0 < R₀) (C : ℝ) (d : ℕ → ℝ)
    (hlo : 0 ≤ d R₀) (hhi : d (2 * R₀) ≤ 4 * C * (↑(2 * R₀) : ℝ)) :
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ step d R ≤ 8 * C := by
  by_contra! h
  have hx : (∑ _ ∈ range R₀, 8 * C) < ∑ r ∈ range R₀, step d (R₀ + r) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hR.ne')
    intro r hr
    have := mem_range.mp hr
    exact h _ (by omega) (by omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hx
  have he : (∑ r ∈ range R₀, step d (R₀ + r)) = d (2 * R₀) - d R₀ := by
    simpa only [step, Nat.add_assoc, two_mul, Nat.add_zero] using
      sum_range_sub (fun r => d (R₀ + r)) R₀
  rw [he] at hx
  push_cast at hhi
  linarith

/-- Simultaneous scalar version of (3). Here u is the one-direction arm
cost for a uniform ordered pair. The reverse direction has the same mean.
The comparison cost bound is the averaged form of (2) at each length. -/
theorem profile_bounds {m R₀ : ℕ} (hR : 0 < R₀) (hm : 4 * R₀ ≤ m)
    (C : ℝ) (d u pair : ℕ → ℝ)
    (hzero : d 0 = 0)
    (hnonneg : ∀ r ≤ m, 0 ≤ d r)
    (hblock : ∀ r, 0 < r → 2 * r ≤ m → d r ≤ 4 * C * r)
    (harm : ∀ r, r + 2 ≤ m → 0 ≤ u r ∧ ((m : ℝ) - r - 1) * u r ≤ step d r)
    (hpair : ∀ r, r + 2 ≤ m → pair r ≤ step d (r + 1) - step d r + 2 * u r) :
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ step d R ≤ 8 * C ∧
      avg R (step d) ≤ 4 * C ∧
      avg R u ≤ 4 * C / ((m : ℝ) - R) ∧
      avg R pair ≤ 8 * C / (R : ℝ) + 8 * C / ((m : ℝ) - R) := by
  obtain ⟨R, h₀, h₁, hcost⟩ := cutoff hR C d (hnonneg _ (by omega))
    (hblock _ (by omega) (by omega))
  have hp : 0 < R := by omega
  have hp' : 0 < (R : ℝ) := by exact_mod_cast hp
  have hm' : 0 < (m : ℝ) - R := sub_pos.mpr (by exact_mod_cast (show R < m by omega))
  have hd : avg R (step d) ≤ 4 * C := by
    unfold avg step
    rw [sum_range_sub, hzero, sub_zero, div_le_iff₀ hp']
    exact hblock R hp (by omega)
  have hu : avg R u ≤ 4 * C / ((m : ℝ) - R) := by
    rw [le_div_iff₀ hm']
    refine le_trans ?_ hd
    unfold avg
    rw [div_mul_eq_mul_div, sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun r hr => ?_) hp'.le
    have hr' := mem_range.mp hr
    obtain ⟨hu₀, hu₁⟩ := harm r (by omega)
    have hr'' : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr'
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hr'']) hu₀).trans hu₁
  refine ⟨R, h₀, h₁, hcost, hd, hu, ?_⟩
  have hz : 0 ≤ step d 0 := by
    rw [step, hzero, sub_zero]
    exact hnonneg _ (by omega)
  calc
    _ ≤ avg R (fun r => step d (r + 1) - step d r + 2 * u r) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun r hr => hpair r ?_) hp'.le
      have := mem_range.mp hr
      omega
    _ = (step d R - step d 0) / R + 2 * avg R u := by
      unfold avg
      rw [sum_add_distrib, sum_range_sub, ← mul_sum, add_div, mul_div_assoc]
    _ ≤ 8 * C / R + 2 * (4 * C / ((m : ℝ) - R)) :=
      add_le_add (div_le_div_of_nonneg_right ((sub_le_self _ hz).trans hcost) hp'.le)
        (mul_le_mul_of_nonneg_left hu (by norm_num))
    _ = _ := by ring

variable {m : ℕ}

/-- A common requirement on any number of blocks of a fixed size. -/
def Packed (D : Finset (Fin m) → ℝ) (T : ℝ) (t r : ℕ) : Prop :=
  ∀ B : Fin t → Finset (Fin m), (∀ i, (B i).card = r) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∑ i, D (B i)) ≤ T

private theorem mean_sum {ι : Type*} (s : Finset ι)
    (f : ι → Equiv.Perm (Fin m) → ℝ) :
    (∑ i ∈ s, mean (f i)) = mean (fun π => ∑ i ∈ s, f i π) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- Permute disjoint fixed blocks. Every block gives exactly the mean
divergence at size r and their total is bounded by the packing hypothesis. -/
theorem packing_mean {t r : ℕ} (D : Finset (Fin m) → ℝ) (T : ℝ)
    (h : t * r ≤ m) (hpack : Packed D T t r) :
    (t : ℝ) * level D r ≤ T := by
  obtain ⟨e⟩ : Nonempty (Fin t × Fin r ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let B (i : Fin t) := (univ : Finset (Fin r)).map
    ((Function.Embedding.sectR i (Fin r)).trans e)
  have hc (i) : (B i).card = r := by simp [B]
  have hdis (i j : Fin t) (hne : i ≠ j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, hb⟩ := mem_map.mp hj
    exact hne (congrArg Prod.fst (e.injective (show e (i,a) = e (j,b) from hb.symm)))
  calc
    _ = ∑ _i : Fin t, level D r := by simp
    _ = ∑ i, mean (fun π => D ((B i).map π.toEmbedding)) := by
      simp only [mean_set, hc]
    _ = mean (fun π => ∑ i, D ((B i).map π.toEmbedding)) := mean_sum _ _
    _ ≤ mean (b := m) (fun _ => T) := by
      apply mean_le
      intro π
      exact hpack (fun i => (B i).map π.toEmbedding) (by simp [hc])
        (fun i j hne => (disjoint_map π.toEmbedding).mpr (hdis i j hne))
    _ = _ := mean_const T

/-- From (1), averaged over all full blocks of size r. -/
theorem block_bound {r : ℕ} (D : Finset (Fin m) → ℝ) (C : ℝ)
    (hr : 0 < r) (hm : 2 * r ≤ m) (hd : 0 ≤ level D r)
    (hp : Packed D (2 * C * m) (m / r) r) :
    level D r ≤ 4 * C * r := by
  have hb := packing_mean D _ (Nat.div_mul_le_self m r) hp
  have hdiv : m ≤ 2 * (m / r) * r := by
    rw [mul_assoc]
    have := Nat.lt_div_mul_add (a := m) hr
    omega
  have hdiv' : (m : ℝ) ≤ 2 * ((m / r : ℕ) : ℝ) * r := by exact_mod_cast hdiv
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by exact_mod_cast (show 0 < m by omega))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiv' hd
    _ = 2 * r * (↑(m / r) * level D r) := by ring
    _ ≤ 2 * r * (2 * C * m) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Step 4, for the outside columns. Here m is the number of columns and
T bounds the sum of divergences on disjoint pairs of columns. -/
theorem column_bound (D : Finset (Fin m) → ℝ) (T : ℝ) (hm : 2 ≤ m)
    (hd : 0 ≤ level D 2) (hp : Packed D T (m / 2) 2) :
    level D 2 ≤ 2 * T / ((m : ℝ) - 1) := by
  have hb := packing_mean D _ (Nat.div_mul_le_self m 2) hp
  have hh : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))), mul_comm]
  refine (mul_le_mul_of_nonneg_right hh hd).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- A cost after averaging the observations, before choosing the history
index set and ordered pair of fresh indices. -/
abbrev Cost (m : ℕ) := Finset (Fin m) → Fin m → Fin m → ℝ

/-- Randomly relabel the history and the distinguished pair together. -/
def pairMean (f : Cost m) (A : Finset (Fin m)) (i j : Fin m) : ℝ :=
  mean fun π => f (A.map π.toEmbedding) (π i) (π j)

private theorem swap_mean (f : Cost m) (A : Finset (Fin m))
    (i j k l : Fin m) (hk : k ∉ A) (hl : l ∉ A) :
    pairMean f A i j = pairMean f A (Equiv.swap k l i) (Equiv.swap k l j) := by
  have hfix : A.map (Equiv.swap k l).toEmbedding = A := by
    apply map_eq_of_subset
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simpa only [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne
      (show y ≠ k by rintro rfl; contradiction) (show y ≠ l by rintro rfl; contradiction)]
  unfold pairMean mean
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k l)) _ _ fun π => ?_
  conv_lhs => rw [← hfix, map_map]
  rfl

/-- The row bound for arbitrary histories costs one factor for each
admissible second site, because all such choices have the same mean. -/
theorem arm_average (D : Finset (Fin m) → ℝ) (u : Cost m)
    (hrow : ∀ H i, i ∉ H →
      ∑ j ∈ (insert i H)ᶜ, u H i j ≤ D (insert i H) - D H)
    (A : Finset (Fin m)) (i j : Fin m) (hi : i ∉ A) (hj : j ∉ A) (hne : i ≠ j) :
    ((m : ℝ) - A.card - 1) * pairMean u A i j ≤ step (level D) A.card := by
  have hc : (((insert i A)ᶜ.card : ℕ) : ℝ) = (m : ℝ) - A.card - 1 := by
    have hle : A.card + 1 ≤ m := by
      simpa only [Fintype.card_fin, card_insert_of_notMem hi] using (insert i A).card_le_univ
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem hi, Nat.cast_sub hle]
    push_cast
    ring
  calc
    _ = ∑ _k ∈ (insert i A)ᶜ, pairMean u A i j := by rw [sum_const, nsmul_eq_mul, hc]
    _ = ∑ k ∈ (insert i A)ᶜ, pairMean u A i k := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hki, hka⟩ : k ≠ i ∧ k ∉ A := by simpa using hk
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne hki.symm] using
        swap_mean u A i j j k hj hka
    _ = mean (fun π => ∑ k ∈ (insert i A)ᶜ, u (A.map π.toEmbedding) (π i) (π k)) :=
      mean_sum _ _
    _ ≤ mean (fun π => D ((insert i A).map π.toEmbedding) - D (A.map π.toEmbedding)) := by
      apply mean_le
      intro π
      have hi' : π i ∉ A.map π.toEmbedding := by simpa only [mem_map_equiv, Equiv.symm_apply_apply]
      have hmap : ((insert i A)ᶜ.map π.toEmbedding) =
          (insert (π i) (A.map π.toEmbedding))ᶜ := by
        rw [← show (insert i A).map π.toEmbedding = insert (π i) (A.map π.toEmbedding) from
          map_insert π.toEmbedding i A]
        ext k
        simp only [mem_map_equiv, mem_compl]
      rw [map_insert, Equiv.coe_toEmbedding]
      have hx := hrow _ _ hi'
      rw [← hmap, sum_map] at hx
      exact hx
    _ = _ := mean_increment D A i hi

private theorem mean_add (f g : Equiv.Perm (Fin m) → ℝ) :
    mean (fun π => f π + g π) = mean f + mean g := by
  rw [mean, sum_add_distrib, add_div]
  rfl

/-- Average the comparison identity over the same permutation as the
arm bound. Its two directed arm costs have equal means by transposition. -/
theorem pair_average (D : Finset (Fin m) → ℝ) (u pair : Cost m)
    (hpair : ∀ H i j, i ∉ H → j ∉ H → i ≠ j →
      pair H i j ≤ D (insert i (insert j H)) - D H -
        (D (insert i H) - D H) - (D (insert j H) - D H) + u H i j + u H j i)
    (A : Finset (Fin m)) (i j : Fin m) (hi : i ∉ A) (hj : j ∉ A) (hne : i ≠ j) :
    pairMean pair A i j ≤ step (level D) (A.card + 1) - step (level D) A.card +
      2 * pairMean u A i j := by
  have hs : pairMean u A j i = pairMean u A i j := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using swap_mean u A j i i j hi hj
  have hi' : i ∉ insert j A := by simp [hi, hne]
  calc
    _ ≤ mean (fun π =>
      ((D ((insert i (insert j A)).map π.toEmbedding) - D ((insert j A).map π.toEmbedding)) -
       (D ((insert i A).map π.toEmbedding) - D (A.map π.toEmbedding))) +
       u (A.map π.toEmbedding) (π i) (π j) + u (A.map π.toEmbedding) (π j) (π i)) := by
      apply mean_le
      intro π
      have hiπ : π i ∉ A.map π.toEmbedding := by simpa only [mem_map_equiv, Equiv.symm_apply_apply]
      have hjπ : π j ∉ A.map π.toEmbedding := by simpa only [mem_map_equiv, Equiv.symm_apply_apply]
      simp only [map_insert, Equiv.coe_toEmbedding]
      linarith only [hpair _ _ _ hiπ hjπ (π.injective.ne hne)]
    _ = _ := by
      rw [mean_add, mean_add, mean_sub, mean_increment D _ i hi', mean_increment D _ i hi,
        card_insert_of_notMem hj]
      unfold pairMean at hs ⊢
      rw [hs, two_mul, ← add_assoc]
      rfl

/-- Mean cost for a uniform history of size r and an ordered fresh pair.
Lengths without room for the pair do not enter the estimates. -/
def atLength (f : Cost m) (r : ℕ) : ℝ :=
  if h : r + 2 ≤ m then
    pairMean f (first m r) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
  else 0

/-- The simultaneous bounds with explicit disjoint-block, arm-row and
comparison hypotheses. D is the divergence on each history set. The
costs u and pair are conditional divergences averaged over the history
values. All three quantities may be sums over the two secret branches. -/
theorem history_bounds {R₀ : ℕ} (hR : 0 < R₀) (hm : 4 * R₀ ≤ m) (C : ℝ)
    (D : Finset (Fin m) → ℝ) (u pair : Cost m)
    (hzero : D ∅ = 0) (hd : ∀ H, 0 ≤ D H)
    (hp : ∀ r, 0 < r → 2 * r ≤ m → Packed D (2 * C * m) (m / r) r)
    (hu : ∀ H i j, i ∉ H → j ∉ H → i ≠ j → 0 ≤ u H i j)
    (hrow : ∀ H i, i ∉ H → ∑ j ∈ (insert i H)ᶜ, u H i j ≤ D (insert i H) - D H)
    (hpair : ∀ H i j, i ∉ H → j ∉ H → i ≠ j →
      pair H i j ≤ D (insert i (insert j H)) - D H -
        (D (insert i H) - D H) - (D (insert j H) - D H) + u H i j + u H j i) :
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ profile D R ≤ 8 * C ∧
      avg R (profile D) ≤ 4 * C ∧
      avg R (atLength u) ≤ 4 * C / ((m : ℝ) - R) ∧
      avg R (atLength pair) ≤ 8 * C / (R : ℝ) + 8 * C / ((m : ℝ) - R) := by
  have hn (r : ℕ) : 0 ≤ level D r := by
    rw [← mean_const (b := m) 0]
    exact mean_le fun _ => hd _
  refine profile_bounds hR hm C (level D) (atLength u) (atLength pair) ?_
    (fun r _ => hn r) (fun r hr hrm => block_bound D C hr hrm (hn r) (hp r hr hrm)) ?_ ?_
  · have hempty : first m 0 = ∅ := by simp [first]
    simp only [level, hempty, map_empty, hzero, mean_const]
  · intro r hr
    let i : Fin m := ⟨r, by omega⟩
    let j : Fin m := ⟨r + 1, by omega⟩
    have hi : i ∉ first m r := by simp [first, i]
    have hj : j ∉ first m r := by simp [first, j]
    have hne : i ≠ j := by simp [i,j]
    have hc : (first m r).card = r := card_first (by omega)
    rw [atLength, dite_eq_left hr]
    constructor
    · rw [← mean_const (b := m) 0]
      apply mean_le
      intro π
      exact hu _ (π i) (π j) (by simpa only [mem_map_equiv, Equiv.symm_apply_apply])
        (by simpa only [mem_map_equiv, Equiv.symm_apply_apply]) (π.injective.ne hne)
    · simpa only [hc] using arm_average D u hrow _ i j hi hj hne
  · intro r hr
    let i : Fin m := ⟨r, by omega⟩
    let j : Fin m := ⟨r + 1, by omega⟩
    have hi : i ∉ first m r := by simp [first, i]
    have hj : j ∉ first m r := by simp [first, j]
    have hne : i ≠ j := by simp [i,j]
    have hc : (first m r).card = r := card_first (by omega)
    simpa only [atLength, dite_eq_left hr, hc] using pair_average D u pair hpair _ i j hi hj hne

open RelativeEntropy

/-- Obtain the combinatorial packing input directly from a product
inequality for observations of disjoint blocks. -/
theorem packed_of_product {Ω A : Type*} [Fintype Ω] [Fintype A] {q p : Ω → ℝ}
    {t r : ℕ} (obs : Finset (Fin m) → Ω → A) {L : ℝ} (hL : 0 < L)
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1)
    (hprod : ∀ B : Fin t → Finset (Fin m), (∀ i, (B i).card = r) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ProductBound p (fun i => obs (B i)) L) :
    Packed (fun H => kl (marginal q (obs H)) (marginal p (obs H))) (L * kl q p) t r := by
  intro B hc hdis
  exact kl_packing _ hL hq hp hdom hq1 (hprod B hc hdis)

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- Relative entropy after revealing one particular history set. -/
def historyKL (obs : Finset (Fin m) → Ω → A) (q p : Ω → ℝ) (H : Finset (Fin m)) :=
  kl (marginal q (obs H)) (marginal p (obs H))

theorem historyKL_nonneg (obs : Finset (Fin m) → Ω → A) {q p : Ω → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) (H : Finset (Fin m)) :
    0 ≤ historyKL obs q p H := by
  refine kl_nonneg (marginal_nonneg hq _) (marginal_nonneg hp _) ?_ ?_ ?_
  · intro a ha
    exact lt_of_le_of_ne (marginal_nonneg hp _ _) fun h =>
      ha.ne' (marginal_zero_of_zero hq hp hdom _ _ h.symm)
  · simpa only [mul_one, hq1] using marginal_sum q (obs H) (fun _ => 1)
  · simpa only [mul_one, hp1] using marginal_sum p (obs H) (fun _ => 1)

/-- For independent columns, after fixing the history vertices, the
uniform pair of columns has divergence at most 2 D / (m - 1). Only the
factorization of expectations on disjoint pairs of columns is required. -/
theorem column_KL_bound (hm : 2 ≤ m) (obs : Finset (Fin m) → Ω → A)
    {q p : Ω → ℝ} (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ x, 0 < q x → 0 < p x) (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1)
    (hind : ∀ B : Fin (m / 2) → Finset (Fin m), (∀ i, (B i).card = 2) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ∀ g : Fin (m / 2) → A → ℝ,
      (∑ x, p x * ∏ i, g i (obs (B i) x)) = ∏ i, ∑ x, p x * g i (obs (B i) x)) :
    level (historyKL obs q p) 2 ≤ 2 * kl q p / ((m : ℝ) - 1) := by
  refine column_bound _ _ hm ?_ ?_
  · rw [← mean_const (b := m) 0]
    exact mean_le fun _ => historyKL_nonneg obs hq hp hdom hq1 hp1 _
  · have h := packed_of_product (t := m / 2) (r := 2) obs zero_lt_one hq hp hdom hq1
      (fun B hc hdis => productBound_one _ (hind B hc hdis))
    rw [one_mul] at h
    exact h

private theorem historyKL_empty (obs : Finset (Fin m) → Ω → A) {q p : Ω → ℝ}
    (hempty : ∃ a, ∀ x, obs ∅ x = a)
    (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) : historyKL obs q p ∅ = 0 := by
  obtain ⟨a, ha⟩ := hempty
  unfold historyKL kl
  refine sum_eq_zero fun b _ => ?_
  by_cases he : a = b
  · simp [marginal, ha, he, hq1, hp1]
  · simp [marginal, ha, he]

/-- Sum the costs of the two branches before sampling a common length. -/
def both (f : Bool → Cost m) : Cost m :=
  fun H i j => f false H i j + f true H i j

/-- Equation (3) for actual projected divergences of the two branches.
The assumptions still needed from the reference model are the product
inequality for disjoint blocks, the arm row bound and the comparison
identity after conditioning and averaging over history values. -/
theorem two_branch_bounds {R₀ : ℕ} (hR : 0 < R₀) (hm : 4 * R₀ ≤ m)
    (obs : Finset (Fin m) → Ω → A) (q : Bool → Ω → ℝ) (p : Ω → ℝ)
    (C : ℝ) (u pair : Bool → Cost m)
    (hq : ∀ s x, 0 ≤ q s x) (hp : ∀ x, 0 ≤ p x)
    (hdom : ∀ s x, 0 < q s x → 0 < p x)
    (hq1 : ∀ s, ∑ x, q s x = 1) (hp1 : ∑ x, p x = 1)
    (hC : kl (q false) p + kl (q true) p ≤ C * m)
    (hempty : ∃ a, ∀ x, obs ∅ x = a)
    (hprod : ∀ r, 0 < r → 2 * r ≤ m → ∀ B : Fin (m / r) → Finset (Fin m),
      (∀ i, (B i).card = r) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        ProductBound p (fun i => obs (B i)) 2)
    (hu : ∀ s H i j, i ∉ H → j ∉ H → i ≠ j → 0 ≤ u s H i j)
    (hrow : ∀ s H i, i ∉ H → ∑ j ∈ (insert i H)ᶜ, u s H i j ≤
      historyKL obs (q s) p (insert i H) - historyKL obs (q s) p H)
    (hpair : ∀ s H i j, i ∉ H → j ∉ H → i ≠ j →
      let D := historyKL obs (q s) p
      pair s H i j ≤ D (insert i (insert j H)) - D H -
        (D (insert i H) - D H) - (D (insert j H) - D H) + u s H i j + u s H j i) :
    let D := fun H => historyKL obs (q false) p H + historyKL obs (q true) p H
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ profile D R ≤ 8 * C ∧
      avg R (profile D) ≤ 4 * C ∧
      avg R (atLength (both u)) ≤ 4 * C / ((m : ℝ) - R) ∧
      avg R (atLength (both pair)) ≤ 8 * C / (R : ℝ) + 8 * C / ((m : ℝ) - R) := by
  intro D
  refine history_bounds hR hm C D (both u) (both pair) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [D, historyKL_empty obs hempty (hq1 false) hp1,
      historyKL_empty obs hempty (hq1 true) hp1, add_zero]
  · intro H
    exact add_nonneg (historyKL_nonneg obs (hq false) hp (hdom false) (hq1 false) hp1 H)
      (historyKL_nonneg obs (hq true) hp (hdom true) (hq1 true) hp1 H)
  · intro r hr hrm B hc hdis
    have h (s : Bool) : (∑ i, historyKL obs (q s) p (B i)) ≤ 2 * kl (q s) p :=
      packed_of_product obs (by norm_num) (hq s) hp (hdom s) (hq1 s)
        (hprod r hr hrm) B hc hdis
    simp only [D, sum_add_distrib]
    linarith only [h false, h true, hC]
  · intro H i j hi hj hij
    exact add_nonneg (hu false H i j hi hj hij) (hu true H i j hi hj hij)
  · intro H i hi
    simp only [both, D, sum_add_distrib]
    linarith only [hrow false H i hi, hrow true H i hi]
  · intro H i j hi hj hij
    simp only [both, D]
    linarith only [hpair false H i j hi hj hij, hpair true H i j hi hj hij]

end UniversalClique.HistoryChoice
end
