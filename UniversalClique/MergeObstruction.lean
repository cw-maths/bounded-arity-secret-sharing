module

public import UniversalClique.MergeTest
public import UniversalClique.Retained

/-!
# A finite obstruction for two merged histories

Once the input experiments are constructed, one fixed clipping threshold
suffices for all pool sizes. At least one of the two single-history tests
must have substantial weighted error, or at least one discarded column pair
must have substantial average information cost.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open MergeUpper

/-- These thresholds are in terms of one-site weights bounded by K.
The first quantity bounds the weighted error for a single history,
the second the mean KL of the two columns of the discarded history. -/
def Small (K e D : ℝ) : Prop :=
  K ^ 2 * e ≤ 1 / 128 ∧ K ^ 8 * D ≤ 2 * (1 / 128) ^ 2

private theorem scaled_error {K e D : ℝ} (hD : 0 ≤ D) (h : Small K e D) :
    K ^ 2 * (e + K ^ 2 * Real.sqrt (D / 2)) ≤ 1 / 64 := by
  have hsq : (K ^ 4 * Real.sqrt (D / 2)) ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D / 2)]
    linarith only [h.2]
  have hroot : K ^ 4 * Real.sqrt (D / 2) ≤ 1 / 128 := by
    nlinarith only [hsq]
  linarith only [hroot, h.1]

namespace Experiment

variable {J A B I X V L Z D E : Type}
variable [Fintype J] [Fintype A] [Fintype B] [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype V] [Fintype L] [Fintype Z] [Fintype D] [Fintype E]
variable {m : Experiment J A B I X V L Z} {K e₀ e₁ D₀ D₁ : ℝ}

/-- Half the singleton mass retained on average forces a quantitative
error or column cost as soon as the tested pool has size at least 128 K⁴. -/
theorem obstruction_of_overlap (v : m.Valid K) (hn : 1 < (Fintype.card I : ℝ))
    (hpool : 128 * K ^ 4 ≤ (Fintype.card I : ℝ))
    (ho : (Fintype.card I : ℝ) * (1 / 2) ≤ ∑ j, m.w j * ∑ i, m.overlap j i)
    (d : Trial J A B I Z → Bool)
    (c₀ : HasComparison m.law d false m.f₀ K e₀ D₀)
    (c₁ : HasComparison m.law d true m.f₁ K e₁ D₁)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ¬ (Small K e₀ D₀ ∧ Small K e₁ D₁) := by
  rintro ⟨s₀,s₁⟩
  have hl := tradeoff v hn (1/2) (by norm_num) ho d c₀ c₁
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (scaled_error hD₀ s₀) (scaled_error hD₁ s₁)) (sub_nonneg.mpr hn.le)
  dsimp only at hl
  linarith only [hu, hl, hpool, hn]

/-- Finite disjoint-history obstruction with approximate privacy.
C bounds the one-site divergence in each branch, in nats. The history
sampling and comparison conditions are inputs to this theorem. -/
theorem finite_obstruction {r : Raw J A I X D} {s : Raw J B I X E}
    (v : m.Valid K) (hK : 1 < K) (C : ℝ) (hlog : 8 * (C + 1) ≤ Real.log K)
    (hr : r.Valid m.first m.base K) (hs : s.Valid m.second m.base K)
    (hpriv : m.Privacy r s (1 / 4))
    (h₀ : r.cost m.first m.w ≤ (Fintype.card I : ℝ) * C)
    (h₁ : s.cost m.second m.w ≤ (Fintype.card I : ℝ) * C)
    (hpool : 128 * K ^ 4 ≤ (Fintype.card I : ℝ))
    (d : Trial J A B I Z → Bool)
    (c₀ : HasComparison m.law d false m.f₀ K e₀ D₀)
    (c₁ : HasComparison m.law d true m.f₁ K e₁ D₁)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ¬ (Small K e₀ D₀ ∧ Small K e₁ D₁) := by
  have hk4 : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK.le
  have hn : 1 < (Fintype.card I : ℝ) := by linarith only [hk4, hpool]
  have hcost : (C + C + 2) / Real.log K ≤ 1 / 4 :=
    (div_le_iff₀ (Real.log_pos hK)).mpr (by linarith only [hlog])
  have ho := retained_overlap v hK hr hs hpriv h₀ h₁
  exact obstruction_of_overlap v hn hpool
    ((mul_le_mul_of_nonneg_left (by linarith only [hcost]) (Nat.cast_nonneg _)).trans ho)
    d c₀ c₁ hD₀ hD₁

end Experiment
end UniversalClique.Merge
