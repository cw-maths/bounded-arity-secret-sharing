module

public import UniversalClique.HistoryChoice

/-!
# Sampling one history and the tested pool

For a permutation chosen uniformly on all sites, the marginal experiment
of either branch is the one in the history bound. Permute a fixed history
and any fixed pair outside it, or sample the pair in an arbitrary disjoint
pool. Both choices give the same mean for every cost of the triple.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.PartitionSampling

open Finset Prefix HistoryChoice

variable {m R : ℕ}

/-- Relabeling the input to the uniform permutation preserves the average. -/
private theorem relabel (f : Cost m) (S : Finset (Fin m)) (i j : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    pairMean f (S.map τ.toEmbedding) (τ i) (τ j) = pairMean f S i j := by
  unfold pairMean mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_
  rw [map_map]
  rfl

private theorem swap_fresh (f : Cost m) (S : Finset (Fin m)) (i j a b : Fin m)
    (ha : a ∉ S) (hb : b ∉ S) :
    pairMean f S i j = pairMean f S (Equiv.swap a b i) (Equiv.swap a b j) := by
  have hfix : S.map (Equiv.swap a b).toEmbedding = S := by
    apply map_eq_of_subset
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simpa only [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne
      (show y ≠ a by rintro rfl; contradiction) (show y ≠ b by rintro rfl; contradiction)]
  simpa only [hfix] using (relabel f S i j (Equiv.swap a b)).symm

private theorem change_pair (f : Cost m) (S : Finset (Fin m))
    (i j a b : Fin m) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    pairMean f S i j = pairMean f S a b := by
  let k := Equiv.swap i a j
  have hk : k ∉ S := by
    by_cases he : j = a
    · simp [k, he, hi]
    simpa only [k, Equiv.swap_apply_of_ne_of_ne hne.symm he] using hj
  have hak : a ≠ k := by
    simpa only [k, Equiv.swap_apply_left] using (Equiv.swap i a).injective.ne hne
  calc
    _ = pairMean f S a k := by
      simpa only [Equiv.swap_apply_left] using swap_fresh f S i j i a hi ha
    _ = _ := by
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hak hab] using
        swap_fresh f S a k k b hk hb

/-- The full permutation average depends only on the history size. -/
theorem pair_atLength (f : Cost m) (S : Finset (Fin m)) (i j : Fin m)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    pairMean f S i j = atLength f S.card := by
  have hm : S.card + 2 ≤ m := by
    have hi' : i ∉ insert j S := by simp [hi, hne]
    simpa only [Fintype.card_fin, card_insert_of_notMem hi', card_insert_of_notMem hj] using
      (insert i (insert j S)).card_le_univ
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq S (first m S.card)
    (card_first (show S.card ≤ m by omega)).symm
  have hi' : τ i ∉ first m S.card := by rw [← hτ]; simpa only [mem_map_equiv, Equiv.symm_apply_apply]
  have hj' : τ j ∉ first m S.card := by rw [← hτ]; simpa only [mem_map_equiv, Equiv.symm_apply_apply]
  rw [← relabel f S i j τ, hτ, atLength, dite_eq_left hm]
  refine change_pair f _ _ _ _ _ hi' hj' (τ.injective.ne hne) ?_ ?_ ?_ <;> simp [first]

/-- The same identity using image notation. -/
theorem image_atLength (f : Cost m) (S : Finset (Fin m)) (i j : Fin m)
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    mean (fun σ => f (S.image σ) (σ i) (σ j)) = atLength f S.card := by
  simpa only [pairMean, map_eq_image, Equiv.coe_toEmbedding] using
    pair_atLength f S i j hi hj hne

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Mean over ordered distinct indices of the tested pool. -/
def pool (f : Cost m) (S : Finset (Fin m)) (e : I ↪ Fin m) (σ : Equiv.Perm (Fin m)) :=
  (∑ i, ∑ j, if i = j then 0 else f (S.map σ.toEmbedding) (σ (e i)) (σ (e j))) /
    ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1))

omit [DecidableEq I] in
private theorem mean_sum (f : I → Equiv.Perm (Fin m) → ℝ) :
    mean (fun σ => ∑ i, f i σ) = ∑ i, mean (f i) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- The tested pool may be smaller than the complement of the history.
The permutation acts jointly on the history and the pool. -/
theorem pool_atLength (f : Cost m) (S : Finset (Fin m)) (e : I ↪ Fin m)
    (hn : 2 ≤ Fintype.card I) (hfresh : ∀ i, e i ∉ S) :
    mean (pool f S e) = atLength f S.card := by
  have hn' : (1 : ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I from hn)
  have hdiv (g : Equiv.Perm (Fin m) → ℝ) (d : ℝ) :
      mean (fun σ => g σ / d) = mean g / d := by
    simp only [mean, div_eq_mul_inv, ← sum_mul]
    ring
  have hmean (i j : I) :
      mean (fun σ => if i = j then 0 else f (S.map σ.toEmbedding) (σ (e i)) (σ (e j))) =
        atLength f S.card - (if i = j then atLength f S.card else 0) := by
    by_cases h : i = j
    · simp [h, mean_const]
    simp only [ite_eq_right h, sub_zero]
    exact pair_atLength f _ _ _ (hfresh i) (hfresh j) (e.injective.ne h)
  unfold pool
  rw [hdiv, div_eq_iff (mul_pos (zero_lt_one.trans hn') (sub_pos.mpr hn')).ne']
  simp only [mean_sum, hmean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  ring

/-- Draw a common history length and full permutation. A subsequent
local choice inside a history pool can be made separately by each branch. -/
abbrev Context (m R : ℕ) := Fin R × Equiv.Perm (Fin m)

def weight (_ : Context m R) : ℝ :=
  1 / ((R : ℝ) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ))

theorem weight_nonneg (x : Context m R) : 0 ≤ weight x := by
  unfold weight
  positivity

theorem weight_sum (hR : 0 < R) : ∑ x : Context m R, weight x = 1 := by
  unfold weight
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_div_cancel₀ _ (by positivity)

variable {U : Type} [Fintype U]

/-- Average first over the permutation. The law of the local draw may
depend on the common length but must not depend on the permutation. -/
theorem mix (g : ℕ → ℝ) (t : Fin R → U → Equiv.Perm (Fin m) → ℝ)
    (α : Fin R → U → ℝ) (hα : ∀ r, ∑ u, α r u = 1)
    (ht : ∀ r u, mean (t r u) = g r) :
    (∑ x : Context m R, weight x * ∑ u, α x.1 u * t x.1 u x.2) = avg R g := by
  have he (r : Fin R) (u : U) :
      ∑ π, t r u π = g r * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
    exact (div_eq_iff (by exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin m))))).mp
      (ht r u)
  rw [Fintype.sum_prod_type, avg, ← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [weight, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, he, ← sum_mul, hα, one_mul]
  have hp : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_mul_inv, mul_inv_rev, one_mul]
  calc
    _ = g r * (R : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        Fintype.card (Equiv.Perm (Fin m))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hp, mul_one]

/-- The history-only marginal is uniform at every length. -/
theorem mixed_history (D : Finset (Fin m) → ℝ) (S : Fin R → U → Finset (Fin m))
    (α : Fin R → U → ℝ) (hα : ∀ r, ∑ u, α r u = 1)
    (hS : ∀ r u, (S r u).card = r.val) :
    (∑ x : Context m R, weight x * ∑ u, α x.1 u * D ((S x.1 u).map x.2.toEmbedding)) =
      avg R (level D) := by
  apply mix (level D) (fun r u π => D ((S r u).map π.toEmbedding)) α hα
  intro r u
  rw [mean_set, hS]

/-- Uniform over lengths, then a local draw of history positions and a
uniform ordered pair in a disjoint tested pool. This gives the exact
profile average from the history-choice argument. -/
theorem mixed_pool (f : Cost m) (S : Fin R → U → Finset (Fin m)) (e : I ↪ Fin m)
    (hn : 2 ≤ Fintype.card I) (α : Fin R → U → ℝ) (hα : ∀ r, ∑ u, α r u = 1)
    (hS : ∀ r u, (S r u).card = r.val) (hfresh : ∀ r u i, e i ∉ S r u) :
    (∑ x : Context m R, weight x * ∑ u, α x.1 u * pool f (S x.1 u) e x.2) =
      avg R (atLength f) := by
  apply mix (atLength f) (fun r u => pool f (S r u) e) α hα
  intro r u
  rw [pool_atLength f _ e hn (hfresh r u), hS]

omit [DecidableEq I] in
/-- The one-site increment of D, summed over the tested pool. This is
used for the cost of the single-site changes of measure. -/
theorem mixed_increments (D : Finset (Fin m) → ℝ)
    (S : Fin R → U → Finset (Fin m)) (e : I ↪ Fin m)
    (α : Fin R → U → ℝ) (hα : ∀ r, ∑ u, α r u = 1)
    (hS : ∀ r u, (S r u).card = r.val) (hfresh : ∀ r u i, e i ∉ S r u) :
    (∑ x : Context m R, weight x * ∑ u, α x.1 u *
      ∑ i, (D (insert (x.2 (e i)) ((S x.1 u).map x.2.toEmbedding)) -
        D ((S x.1 u).map x.2.toEmbedding))) =
      Fintype.card I * avg R (profile D) := by
  let t := fun (r : Fin R) u (π : Equiv.Perm (Fin m)) =>
    ∑ i, (D ((insert (e i) (S r u)).map π.toEmbedding) - D ((S r u).map π.toEmbedding))
  have ht (r u) : mean (t r u) = Fintype.card I * profile D r := by
    unfold t
    rw [mean_sum]
    simp only [mean_increment D (S r u) _ (hfresh r u _), hS, sum_const, card_univ, nsmul_eq_mul]
  have h := mix (fun k => Fintype.card I * profile D k) t α hα ht
  simpa only [t, map_insert, Equiv.coe_toEmbedding, avg, ← mul_sum, mul_div_assoc] using h

/-- For a single site there is no history in the full privacy test. -/
theorem site_mean (g : Fin m → ℝ) (i : Fin m) :
    mean (fun π => g (π i)) = (∑ k, g k) / (m : ℝ) := by
  have hsame (k : Fin m) : mean (fun π => g (π i)) = mean (fun π => g (π k)) := by
    unfold mean
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k i)) _ _ fun π => ?_
    change g (π i) = g (π (Equiv.swap k i k))
    rw [Equiv.swap_apply_left]
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := i.isLt; omega)
  rw [eq_div_iff hpos.ne', mul_comm]
  calc
    _ = ∑ _ : Fin m, mean (fun π => g (π i)) := by simp
    _ = ∑ k : Fin m, mean (fun π => g (π k)) := sum_congr rfl fun k _ => hsame k
    _ = mean (fun π => ∑ k, g (π k)) := (mean_sum _).symm
    _ = _ := by simp only [Equiv.sum_comp, mean_const]

omit [DecidableEq I] in
/-- The total singleton discrepancy on a random tested pool has the
same per-site mean as the original full family. -/
theorem mixed_sites (g : Fin m → ℝ) (e : I ↪ Fin m) (hR : 0 < R) :
    (∑ x : Context m R, weight x * ∑ i, g (x.2 (e i))) =
      Fintype.card I * ((∑ k, g k) / (m : ℝ)) := by
  let z := Fintype.card I * ((∑ k, g k) / (m : ℝ))
  have he : mean (fun π => ∑ i, g (π (e i))) = z := by
    rw [mean_sum]
    simp only [site_mean, sum_const, card_univ, nsmul_eq_mul, z]
  have h := mix (m := m) (R := R) (fun _ => z)
    (fun _ (_ : Unit) π => ∑ i, g (π (e i))) (fun _ _ => 1)
    (fun _ => by simp) (fun _ _ => he)
  have hp : (R : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_unique, one_mul] at h
  simpa only [avg, sum_const, card_range,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hp] using h

namespace Template

/-- Reserve R slots for each history. Test the remaining m - 2R sites.
The full random permutation is applied after choosing these positions. -/
def tested (m R : ℕ) : Fin (m - 2 * R) ↪ Fin m where
  toFun i := ⟨2 * R + i.val, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

/-- The two banks occupy successive disjoint intervals of length R. -/
def bank (hm : 2 * R ≤ m) (s : Bool) : Fin R ↪ Fin m where
  toFun i := ⟨(if s then R else 0) + i.val, by split <;> omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

def history (hm : 2 * R ≤ m) (s : Bool) (r : Fin R) :=
  (first R r).map (bank hm s)

theorem card (hm : 2 * R ≤ m) (s : Bool) (r : Fin R) : (history hm s r).card = r.val :=
  (card_map _).trans (card_first r.isLt.le)

theorem disjoint (hm : 2 * R ≤ m) (r : Fin R) :
    Disjoint (history hm false r) (history hm true r) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := mem_map.mp hi
  obtain ⟨b, _, he⟩ := mem_map.mp hj
  have h := congrArg Fin.val he
  simp [bank] at h
  omega

theorem fresh (hm : 2 * R ≤ m) (s : Bool) (r : Fin R) (i : Fin (m - 2 * R)) :
    tested m R i ∉ history hm s r := by
  intro hi
  obtain ⟨a, _, he⟩ := mem_map.mp hi
  have h := congrArg Fin.val he
  cases s <;> simp [bank, tested] at h <;> omega

theorem size (hR : 0 < R) (hm : 3 * R < m) :
    2 ≤ Fintype.card (Fin (m - 2 * R)) ∧ R < Fintype.card (Fin (m - 2 * R)) ∧
      (m : ℝ) / 4 ≤ Fintype.card (Fin (m - 2 * R)) := by
  rw [Fintype.card_fin]
  refine ⟨by omega, by omega, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  exact_mod_cast (show m ≤ (m - 2 * R) * 4 by omega)

/-- The short histories are the first r positions of their own banks.
No additional random choice is required once the permutation is sampled. -/
theorem sample_pair (hm : 2 * R ≤ m) (hn : 2 ≤ m - 2 * R) (s : Bool) (f : Cost m) :
    (∑ x : Context m R, weight x * pool f (history hm s x.1) (tested m R) x.2) =
      avg R (atLength f) := by
  simpa only [Fintype.sum_unique, one_mul] using
    mixed_pool f (fun r (_ : Unit) => history hm s r) (tested m R) (by simpa using hn)
      (fun _ _ => 1) (fun _ => by simp) (fun r _ => card hm s r) (fun r _ => fresh hm s r)

theorem sample_history (hm : 2 * R ≤ m) (s : Bool) (D : Finset (Fin m) → ℝ) :
    (∑ x : Context m R, weight x * D ((history hm s x.1).map x.2.toEmbedding)) =
      avg R (level D) := by
  simpa only [Fintype.sum_unique, one_mul] using
    mixed_history D (fun r (_ : Unit) => history hm s r) (fun _ _ => 1)
      (fun _ => by simp) (fun r _ => card hm s r)

theorem sample_increments (hm : 2 * R ≤ m) (s : Bool) (D : Finset (Fin m) → ℝ) :
    (∑ x : Context m R, weight x *
      ∑ i, (D (insert (x.2 (tested m R i)) ((history hm s x.1).map x.2.toEmbedding)) -
        D ((history hm s x.1).map x.2.toEmbedding))) =
      ((m - 2 * R : ℕ) : ℝ) * avg R (profile D) := by
  simpa only [Fintype.sum_unique, one_mul, Fintype.card_fin] using
    mixed_increments D (fun r (_ : Unit) => history hm s r) (tested m R)
      (fun _ _ => 1) (fun _ => by simp) (fun r _ => card hm s r) (fun r _ => fresh hm s r)

end Template

end UniversalClique.PartitionSampling
end
