module

public import UniversalClique.HistoryRecords
public import UniversalClique.PartitionSampling

/-!
# A common cutoff with separate bounds in both branches

Use the cutoff for the sum of the profiles. Each individual profile
is nonnegative. Telescope the pair identity separately for each branch,
so the bounds require no additional hypotheses on the comparison law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy HistoryChoice Finset Prefix
open scoped Classical

variable {m : ℕ} {Ω H W V A L : Type}
  [Fintype Ω] [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L]

/-- Separate single-history estimates at a common length cutoff. -/
structure Estimates (r : Records m Ω H W V A L) (q p : Ω → ℝ) (C : ℝ) (R : ℕ) : Prop where
  history : avg R (level (historyKL r.hist q p)) ≤ 4 * C * R
  single : avg R (profile (historyKL r.hist q p)) ≤ 4 * C
  arm : avg R (atLength (r.u q p)) ≤ 4 * C / ((m : ℝ) - R)
  reverse : avg R (atLength (fun S i k => r.u q p S k i)) ≤ 4 * C / ((m : ℝ) - R)
  pair : avg R (atLength (r.pair q p)) ≤ 8 * C / R + 8 * C / ((m : ℝ) - R)

variable {r : Records m Ω H W V A L} {q p : Ω → ℝ}

private theorem reverse_eq (u : Cost m) :
    atLength (fun S i k => u S k i) = atLength u := by
  funext n
  by_cases hn : n + 2 ≤ m
  · let i : Fin m := ⟨n, by omega⟩
    let j : Fin m := ⟨n+1, by omega⟩
    have hc : (first m n).card = n := card_first (by omega)
    have he := PartitionSampling.pair_atLength u (first m n) j i
      (by simp [first, j]) (by simp [first, i]) (by simp [i,j])
    rw [hc] at he
    rw [atLength, dite_eq_left hn]
    exact he
  · simp [atLength, hn]

private theorem mean_mono (u v : Cost m)
    (h : ∀ S i j, i ∉ S → j ∉ S → i ≠ j → u S i j ≤ v S i j) (R : ℕ) :
    avg R (atLength u) ≤ avg R (atLength v) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
  apply sum_le_sum
  intro n _
  by_cases hn : n + 2 ≤ m
  · simp only [atLength, dite_eq_left hn, pairMean]
    apply mean_le
    intro π
    apply h
    · simpa only [mem_map_equiv, Equiv.symm_apply_apply] using
        (show (⟨n, by omega⟩ : Fin m) ∉ first m n by simp [first])
    · simpa only [mem_map_equiv, Equiv.symm_apply_apply] using
        (show (⟨n+1, by omega⟩ : Fin m) ∉ first m n by simp [first])
    · apply π.injective.ne
      simp
  · simp [atLength, hn]

private theorem profile_mono (D E : Finset (Fin m) → ℝ)
    (h : ∀ S i, i ∉ S → D (insert i S) - D S ≤ E (insert i S) - E S)
    (n : ℕ) (hn : n < m) :
    profile D n ≤ profile E n := by
  let i : Fin m := ⟨n, hn⟩
  have hi : i ∉ first m n := by simp [first, i]
  have hc : (first m n).card = n := card_first hn.le
  have hd := mean_increment D _ _ hi
  have he := mean_increment E _ _ hi
  rw [hc] at hd he
  rw [← hd, ← he]
  apply mean_le
  intro π
  rw [map_insert]
  exact h _ _ (by simpa only [Equiv.coe_toEmbedding, mem_map_equiv, Equiv.symm_apply_apply])

private theorem level_bound (D : Finset (Fin m) → ℝ) (C : ℝ) (R : ℕ)
    (hR : 0 < R) (h0 : level D 0 = 0)
    (hn : ∀ k, k < R → 0 ≤ profile D k) (he : avg R (profile D) ≤ 4*C) :
    avg R (level D) ≤ 4 * C * R := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have htop : level D R ≤ 4*C*R := by
    unfold avg profile at he
    rw [sum_range_sub, h0, sub_zero, div_le_iff₀ hR'] at he
    exact he
  apply le_trans _ htop
  rw [avg, div_le_iff₀ hR', mul_comm]
  calc
    _ ≤ ∑ _ ∈ range R, level D R := by
      refine sum_le_sum fun k hk => ?_
      have hkr := mem_range.mp hk
      have hsum : ∑ l ∈ range k, profile D l ≤ ∑ l ∈ range R, profile D l :=
        sum_le_sum_of_subset_of_nonneg (range_mono hkr.le)
          (fun l hl _ => hn l (mem_range.mp hl))
      simpa only [profile, sum_range_sub, h0, sub_zero] using hsum
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

variable (ref : r.Reference p) (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
  (hd : ∀ ω, 0 < q ω → 0 < p ω)

include ref hq hp hd

private theorem increment_nonneg (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    0 ≤ historyKL r.hist q p (insert i S) - historyKL r.hist q p S := by
  refine le_trans (sum_nonneg ?_) (row ref hq hp hd S i hi)
  intro j hj
  simp only [mem_compl, mem_insert, not_or] at hj
  exact u_nonneg ref hq hp hd S i j hi hj.2 (Ne.symm hj.1)

private theorem individual_pair_le (C : ℝ) (R : ℕ) (hR : 0 < R) (hm : R + 1 ≤ m)
    (hcut : profile (historyKL r.hist q p) R ≤ 8 * C)
    (hzero : 0 ≤ profile (historyKL r.hist q p) 0)
    (ha : avg R (atLength (r.u q p)) ≤ 4 * C / ((m : ℝ) - R)) :
    avg R (atLength (r.pair q p)) ≤ 8 * C / R + 8 * C / ((m : ℝ) - R) := by
  let d := profile (historyKL r.hist q p)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  calc
    _ ≤ avg R (fun k => d (k+1) - d k + 2 * atLength (r.u q p) k) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) hR'.le
      have hkr := mem_range.mp hk
      have hk' : k + 2 ≤ m := by omega
      let i : Fin m := ⟨k, by omega⟩
      let j : Fin m := ⟨k+1, by omega⟩
      have hi : i ∉ first m k := by simp [first, i]
      have hj : j ∉ first m k := by simp [first, j]
      have hne : i ≠ j := by simp [i,j]
      have hc : (first m k).card = k := card_first (by omega)
      have hx := pair_average (historyKL r.hist q p) (r.u q p) (r.pair q p)
        (fun S x y hx hy hn => (pair_eq ref hq hp hd S x y hx hy hn).le) _ i j hi hj hne
      simpa only [atLength, dite_eq_left hk', hc, d, profile, step] using hx
    _ = (d R - d 0) / R + 2 * avg R (atLength (r.u q p)) := by
      unfold avg
      rw [sum_add_distrib, sum_range_sub, ← mul_sum, add_div, mul_div_assoc]
    _ ≤ 8 * C / R + 2 * (4 * C / ((m : ℝ) - R)) :=
      add_le_add (div_le_div_of_nonneg_right ((sub_le_self _ hzero).trans hcut) hR'.le)
        (mul_le_mul_of_nonneg_left ha (by norm_num))
    _ = _ := by ring

omit hq hd in
/-- The same cutoff works for both secrets and both orders of the directed arm. -/
theorem estimates (b : Bool → Ω → ℝ) (hb : ∀ s ω, 0 ≤ b s ω)
    (hdom : ∀ s ω, 0 < b s ω → 0 < p ω)
    (hb1 : ∀ s, ∑ ω, b s ω = 1) (hp1 : ∑ ω, p ω = 1) (C : ℝ)
    (_hC : 0 ≤ C) (hkl : kl (b false) p + kl (b true) p ≤ C * m)
    {R₀ : ℕ} (hR : 0 < R₀) (hm : 4 * R₀ ≤ m) :
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ ∀ s, r.Estimates (b s) p C R := by
  obtain ⟨R,hlo,hhi,hcut,havg,harm,_⟩ := bounds ref hp b hb hdom hb1 hp1 C hkl hR hm
  refine ⟨R,hlo,hhi,fun s => ?_⟩
  have hR' : 0 < R := by omega
  let D := fun s => historyKL r.hist (b s) p
  let E := fun S => D false S + D true S
  have hd (s : Bool) := increment_nonneg ref (hb s) hp (hdom s)
  have hmono (k : ℕ) (hk : k < m) : profile (D s) k ≤ profile E k := by
    refine profile_mono _ _ (fun S i hi => ?_) k hk
    have h0 : 0 ≤ D false (insert i S) - D false S := hd false S i hi
    have h1 : 0 ≤ D true (insert i S) - D true S := hd true S i hi
    unfold E
    cases s <;> linarith
  have hsingle : avg R (profile (D s)) ≤ 4 * C := by
    refine le_trans ?_ havg
    refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (Nat.cast_nonneg R)
    exact hmono k (by have := mem_range.mp hk; omega)
  have harm' : avg R (atLength (r.u (b s) p)) ≤ 4 * C / ((m : ℝ) - R) := by
    refine le_trans (mean_mono _ _ ?_ R) harm
    intro S i j hi hj hne
    have hnn t := u_nonneg ref (hb t) hp (hdom t) S i j hi hj hne
    unfold both
    cases s
    · exact le_add_of_nonneg_right (hnn true)
    · exact le_add_of_nonneg_left (hnn false)
  have hnn (k : ℕ) (hk : k < m) : 0 ≤ profile (D s) k := by
    have h := profile_mono (fun _ => 0) (D s)
      (fun S i hi => by rw [sub_zero]; exact hd s S i hi) k hk
    simpa only [profile, level, mean_const, sub_zero] using h
  have hzero : level (D s) 0 = 0 := by
    obtain ⟨a,ha⟩ := ref.empty
    have hz : historyKL r.hist (b s) p ∅ = 0 := by
      unfold historyKL kl
      refine sum_eq_zero fun x _ => ?_
      by_cases he : a = x
      · simp [marginal, ha, he, hb1, hp1]
      · simp [marginal, ha, he]
    have hf : first m 0 = ∅ := by simp [first]
    simp only [level, hf, map_empty, D, hz, mean_const]
  have hcut' := (hmono R (by omega)).trans hcut
  exact ⟨level_bound _ _ _ hR' hzero (fun k hk => hnn k (by omega)) hsingle, hsingle,
    harm', by rw [reverse_eq]; exact harm',
    individual_pair_le ref (hb s) hp (hdom s) C R hR' (by omega) hcut' (hnn 0 (by omega)) harm'⟩

end UniversalClique.HistoryChain.Records
