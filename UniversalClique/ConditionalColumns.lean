module

public import UniversalClique.ColumnProjection
public import UniversalClique.HistoryChain

/-!
# Constructing the conditional law of discarded columns

The discarded summary and the two columns are observations of a single
finite history. At a summary of zero probability we use the reference law
as a normalized conditional distribution. Every averaged identity below
holds without assuming full support.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ColumnProjection

open RelativeEntropy HistoryChain
open scoped Classical

variable {C H X D A : Type}
variable [Fintype C] [Fintype H] [Fintype X] [Fintype D] [Fintype A]

/-- Complete the conditional law on null summaries with the reference. -/
def posterior (μ : H → ℝ) (s : H → D) (a : H → A) (p : D → A → ℝ)
    (d : D) : A → ℝ :=
  if marginal μ s d = 0 then p d else given μ s a d

omit [Fintype D] [Fintype A] in
theorem posterior_supported (μ : H → ℝ) (s : H → D) (a : H → A) (p : D → A → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (hp : ∀ d x, 0 ≤ p d x)
    (supp : ∀ b, 0 < μ b → 0 < p (s b) (a b)) (d : D) (x : A)
    (hx : 0 < posterior μ s a p d x) : 0 < p d x := by
  unfold posterior at hx
  split at hx
  · exact hx
  · refine lt_of_le_of_ne (hp d x) fun hz => ?_
    have hm : marginal μ (fun b => (s b, a b)) (d, x) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      split
      next he =>
        rcases (hμ b).eq_or_lt with h | h
        · exact h.symm
        · obtain ⟨hs, ha⟩ := Prod.mk.injEq _ _ _ _ |>.mp he
          exact ((supp b h).ne' (by rw [hs, ha]; exact hz.symm)).elim
      next => rfl
    exact hx.ne' (by rw [given, hm, zero_div])

omit [Fintype A] in
/-- Integrating against the true summary law removes the arbitrary
completion on null summaries. The test may be nonlinear in the law. -/
theorem posterior_average (μ : H → ℝ) (s : H → D) (a : H → A) (p : D → A → ℝ)
    (t : D → (A → ℝ) → ℝ) :
    (∑ d, marginal μ s d * t d (posterior μ s a p d)) =
      ∑ d, marginal μ s d * t d (given μ s a d) := by
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : marginal μ s d = 0 <;> simp [posterior, hd]

variable (μ : C → H → ℝ) (k : C → H → X → ℝ) (r : C → X → ℝ)
  (summary : C → H → D) (column : C → H → A) (p : C → D → A → ℝ)
  (fill : C → D → A → X → ℝ)
  (hμ : ∀ c b, 0 ≤ μ c b) (sμ : ∀ c, ∑ b, μ c b = 1)
  (hp : ∀ c d a, 0 ≤ p c d a) (sp : ∀ c d, ∑ a, p c d a = 1)
  (hf : ∀ c d a y, 0 ≤ fill c d a y) (sf : ∀ c d a, ∑ y, fill c d a y = 1)
  (supp : ∀ c b, 0 < μ c b → 0 < p c (summary c b) (column c b))
  (update : ∀ c b, k c b = fill c (summary c b) (column c b))
  (restore : ∀ c d y, ∑ a, p c d a * fill c d a y = r c y)

/-- Form a discard directly from history masses, summary, columns and
the two filling identities. The summary and column laws are derived. -/
def conditional
    (hμ : ∀ c b, 0 ≤ μ c b) (sμ : ∀ c, ∑ b, μ c b = 1)
    (hp : ∀ c d a, 0 ≤ p c d a) (sp : ∀ c d, ∑ a, p c d a = 1)
    (hf : ∀ c d a y, 0 ≤ fill c d a y) (sf : ∀ c d a, ∑ y, fill c d a y = 1)
    (supp : ∀ c b, 0 < μ c b → 0 < p c (summary c b) (column c b))
    (update : ∀ c b, k c b = fill c (summary c b) (column c b))
    (restore : ∀ c d y, ∑ a, p c d a * fill c d a y = r c y) :
    Discard μ k r D A where
  summary := summary
  column := column
  τ c := marginal (μ c) (summary c)
  q c := posterior (μ c) (summary c) (column c) (p c)
  p := p
  fill := fill
  μ_nn := hμ
  μ_sum := sμ
  τ_nn c := marginal_nonneg (hμ c) _
  τ_sum c := by
    simpa only [mul_one, sμ] using marginal_sum (μ c) (summary c) (fun _ => 1)
  q_nn c d a := by
    unfold posterior
    split
    · exact hp c d a
    · exact given_nn _ _ (hμ c) _ _
  q_sum c d := by
    unfold posterior
    split
    · exact sp c d
    next hd => exact given_sum _ _ _ _ (lt_of_le_of_ne (marginal_nonneg (hμ c) _ _) (Ne.symm hd))
  p_nn := hp
  p_sum := sp
  fill_nn := hf
  fill_sum := sf
  supported c := posterior_supported _ _ _ _ (hμ c) (hp c) (supp c)
  project c t := by
    refine (integrate_given (summary c) (column c) (hμ c) t).symm.trans ?_
    exact (posterior_average _ _ _ _ (fun d q => ∑ a, q a * t d a)).symm
  update := update
  restore := restore

/-- Discard cost is the mean divergence of the actual columns given the
actual summary, even though the constructor normalizes at null summaries. -/
theorem conditional_cost (w : C → ℝ) :
    (conditional μ k r summary column p fill hμ sμ hp sp hf sf supp update restore).cost w =
      ∑ c, w c * ∑ d, marginal (μ c) (summary c) d *
        kl (given (μ c) (summary c) (column c) d) (p c d) := by
  refine Finset.sum_congr rfl fun c _ => congrArg (w c * ·) ?_
  exact posterior_average _ _ _ _ (fun d q => kl q (p c d))

/-- If the reference columns come from a complete reference history law,
the discard cost has a second expression by the KL chain rule. The two
reference conditionals only need to agree on summaries actually seen. -/
theorem conditional_cost_chain (w : C → ℝ) (ρ : C → H → ℝ)
    (hρ : ∀ c b, 0 ≤ ρ c b) (hdom : ∀ c b, 0 < μ c b → 0 < ρ c b)
    (href : ∀ c d, 0 < marginal (μ c) (summary c) d →
      p c d = given (ρ c) (summary c) (column c) d) :
    (conditional μ k r summary column p fill hμ sμ hp sp hf sf supp update restore).cost w =
      ∑ c, w c * (info (μ c) (ρ c) (fun b => (summary c b, column c b)) -
        info (μ c) (ρ c) (summary c)) := by
  rw [conditional_cost]
  refine Finset.sum_congr rfl fun c _ => congrArg (w c * ·) ?_
  refine Eq.trans ?_ (kl_chain (summary c) (column c) (hμ c) (hρ c) (hdom c))
  apply Finset.sum_congr rfl
  intro d _
  rcases (marginal_nonneg (hμ c) (summary c) d).eq_or_lt with hd | hd
  · rw [← hd, zero_mul, zero_mul]
  · rw [href c d hd]

end UniversalClique.ColumnProjection

end
