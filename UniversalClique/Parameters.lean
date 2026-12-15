module

public import UniversalClique.MergeObstruction

/-!
# Choosing the clipping level, history range and number of sites

The target error uses (3) and (4), with raw pair decoding error at most ε.
The column budget uses d_r ≤ 4Cr and r < R. The cutoff R can depend on
the experiment. The estimates hold uniformly over every R in the permitted
range once the number of sites m is large enough.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open Filter Topology

/-- Upper estimate from the pair comparison and the two directed arms. -/
def testError (C K ε : ℝ) (R m : ℕ) : ℝ :=
  ε + Real.sqrt (4 * C / R + 4 * C / ((m : ℝ) - R)) +
    2 * K * Real.sqrt (8 * C / ((m : ℝ) - R))

/-- Information bound for two columns of the discarded history. -/
def columnCost (C : ℝ) (R m : ℕ) : ℝ := 8 * C * R / ((m : ℝ) - R)

private theorem large_m (C K ε : ℝ) (R : ℕ)
    (h : K ^ 2 * (ε + Real.sqrt (4 * C / R)) < 1 / 128) :
    ∀ᶠ m in atTop, Small K (testError C K ε R m) (columnCost C R m) := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ) - R) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b + R))]
      with m hmb
    exact le_sub_iff_add_le.mpr hmb
  have he : Tendsto (fun m => K ^ 2 * testError C K ε R m) atTop
      (𝓝 (K ^ 2 * (ε + Real.sqrt (4 * C / R)))) := by
    have a := ((hm.const_div_atTop (4*C)).const_add (4*C/R)).sqrt.const_add ε
    have b := (hm.const_div_atTop (8*C)).sqrt.const_mul (2*K)
    simpa only [testError, add_zero, Real.sqrt_zero, mul_zero] using
      (a.add b).const_mul (K^2)
  have hd : Tendsto (fun m => K ^ 8 * columnCost C R m) atTop (𝓝 0) := by
    simpa only [columnCost, mul_zero] using
      (hm.const_div_atTop (8*C*R)).const_mul (K^8)
  filter_upwards [he.eventually_lt_const h, hd.eventually_lt_const
    (show (0 : ℝ) < 2 * (1/128)^2 by norm_num)] with m h₁ h₂
  exact ⟨h₁.le, h₂.le⟩

/-- A fixed positive error tolerance suffices. The size threshold M is
chosen before the history cutoff R. The tested pool may have any size
n ≥ m/4. -/
theorem parameters (C : ℝ) (hC : 0 ≤ C) :
    ∃ K ε : ℝ, 1 < K ∧ 8 * (4 * C + 1) ≤ Real.log K ∧ 0 < ε ∧
      ∃ R₀ : ℕ, 0 < R₀ ∧ ∃ M : ℕ, ∀ m ≥ M, 4 * R₀ ≤ m ∧
        128 * K ^ 4 ≤ (m : ℝ) / 4 ∧
        ∀ R, R₀ ≤ R → R < 2 * R₀ →
          Small K (testError C K ε R m) (columnCost C R m) := by
  let K := Real.exp (8 * (4*C + 1))
  have hk : 1 < K := Real.one_lt_exp_iff.mpr (by positivity)
  have hk2 : 0 < K ^ 2 := pow_pos (zero_lt_one.trans hk) _
  let ε := (1 / 256) / K ^ 2
  refine ⟨K, ε, hk, le_of_eq (Real.log_exp _).symm, by unfold ε; positivity, ?_⟩
  have hε : K ^ 2 * ε < 1 / 128 := by
    unfold ε
    rw [mul_div_cancel₀ _ hk2.ne']
    norm_num
  have hl : Tendsto (fun R : ℕ => K ^ 2 * (ε + Real.sqrt (4*C/R))) atTop (𝓝 (K^2 * ε)) := by
    simpa only [Real.sqrt_zero, add_zero] using
      ((tendsto_natCast_atTop_atTop.const_div_atTop (4*C)).sqrt.const_add ε).const_mul (K^2)
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hl.eventually_lt_const hε)
  let R₀ := r + 1
  have hall : ∀ᶠ m in atTop, ∀ R ∈ Finset.Ico R₀ (2*R₀),
      Small K (testError C K ε R m) (columnCost C R m) := by
    apply (eventually_all_finset _).2
    intro R hR
    exact large_m _ _ _ _ (hr R (Nat.le_trans (Nat.le_succ _) (Finset.mem_Ico.mp hR).1))
  refine ⟨R₀, Nat.succ_pos _, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop (4*R₀), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (128*K^4 * 4)), hall] with m hm hn ha
  exact ⟨hm, (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr hn,
    fun R h₁ h₂ => ha R (Finset.mem_Ico.mpr ⟨h₁, h₂⟩)⟩

end UniversalClique.Merge
