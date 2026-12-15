module

public import UniversalClique.MergeUpper
public import UniversalClique.ClippingLoss
public import UniversalClique.TrialSampling

/-!
# Projecting a discarded history onto its two columns

Section 1, Step 4. The context C contains the retained history, the test
indices and the unaffected draws. Project the other history H onto its
summary D and pair of columns A. The opposite arms X may be sampled
jointly. Bundling all the relevant crossing edges into one coordinate
lets us apply the comparison estimate directly.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ColumnProjection

open MergeUpper RelativeEntropy
open scoped Classical

variable {Ω C H X D A : Type}
variable [Fintype Ω] [Fintype C] [Fintype H] [Fintype X] [Fintype D] [Fintype A]

/-- The summary consists of the discarded set and its vertices. Given
the context and the summary, q is the law of the two observed columns,
p their reference law. The same filling kernel updates the opposite arms
under either law. The projection only involves the discarded history. -/
structure Discard (μ : C → H → ℝ) (k : C → H → X → ℝ) (r : C → X → ℝ)
    (D A : Type) [Fintype D] [Fintype A] where
  summary : C → H → D
  column : C → H → A
  τ : C → D → ℝ
  q : C → D → A → ℝ
  p : C → D → A → ℝ
  fill : C → D → A → X → ℝ
  μ_nn : ∀ c b, 0 ≤ μ c b
  μ_sum : ∀ c, ∑ b, μ c b = 1
  τ_nn : ∀ c u, 0 ≤ τ c u
  τ_sum : ∀ c, ∑ u, τ c u = 1
  q_nn : ∀ c u a, 0 ≤ q c u a
  q_sum : ∀ c u, ∑ a, q c u a = 1
  p_nn : ∀ c u a, 0 ≤ p c u a
  p_sum : ∀ c u, ∑ a, p c u a = 1
  fill_nn : ∀ c u a y, 0 ≤ fill c u a y
  fill_sum : ∀ c u a, ∑ y, fill c u a y = 1
  supported : ∀ c u a, 0 < q c u a → 0 < p c u a
  project : ∀ c (t : D → A → ℝ), (∑ b, μ c b * t (summary c b) (column c b)) =
    ∑ u, τ c u * ∑ a, q c u a * t u a
  update : ∀ c b, k c b = fill c (summary c b) (column c b)
  restore : ∀ c u y, ∑ a, p c u a * fill c u a y = r c y

theorem sum_unit [Fintype (Unit → A)] (t : (Unit → A) → ℝ) :
    ∑ a, t a = ∑ a, t (fun _ => a) :=
  (Fintype.sum_equiv (Equiv.funUnique Unit A).symm _ _ (fun _ => rfl)).symm

variable {μ : C → H → ℝ} {k : C → H → X → ℝ} {r : C → X → ℝ}

namespace Discard

variable (z : Discard μ k r D A) (w : C → ℝ)

/-- KL of the two columns conditional on the context and summary,
averaged over both. -/
def cost : ℝ := ∑ c, w c * ∑ u, z.τ c u * kl (z.q c u) (z.p c u)

theorem cost_nonneg (hw : ∀ c, 0 ≤ w c) : 0 ≤ z.cost w :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (Finset.sum_nonneg fun u _ =>
    mul_nonneg (z.τ_nn c u) (kl_nonneg (z.q_nn c u) (z.p_nn c u) (z.supported c u)
      (z.q_sum c u) (z.p_sum c u)))

/-- Retaining extra data does not affect the update when the discarded
history and the filling kernel depend on the old context alone. -/
def pull {Y : Type} (π : Y → C) : Discard (μ ∘ π) (k ∘ π) (r ∘ π) D A where
  summary := z.summary ∘ π
  column := z.column ∘ π
  τ := z.τ ∘ π
  q := z.q ∘ π
  p := z.p ∘ π
  fill := z.fill ∘ π
  μ_nn y := z.μ_nn (π y)
  μ_sum y := z.μ_sum (π y)
  τ_nn y := z.τ_nn (π y)
  τ_sum y := z.τ_sum (π y)
  q_nn y := z.q_nn (π y)
  q_sum y := z.q_sum (π y)
  p_nn y := z.p_nn (π y)
  p_sum y := z.p_sum (π y)
  fill_nn y := z.fill_nn (π y)
  fill_sum y := z.fill_sum (π y)
  supported y := z.supported (π y)
  project y := z.project (π y)
  update y := z.update (π y)
  restore y := z.restore (π y)

theorem cost_pull {Y : Type} [Fintype Y] (π : Y → C) (v : Y → ℝ)
    (hm : ∀ t : C → ℝ, (∑ y, v y * t (π y)) = ∑ c, w c * t c) :
    (z.pull π).cost v = z.cost w :=
  hm (fun c => ∑ u, z.τ c u * kl (z.q c u) (z.p c u))

/-- The average discarded-column divergence is unchanged when the
retained history and its external arms are included in the context. -/
theorem cost_kept {J I Z B U : Type} [Fintype J] [Fintype I] [Fintype Z]
    [Fintype B] [Fintype U]
    {μ : J × I × I × Z → H → ℝ} {k : J × I × I × Z → H → X → ℝ}
    {r : J × I × I × Z → X → ℝ} (z : Discard μ k r D A)
    (p : J × I × I × Z → ℝ) (α : J → B → ℝ) (F : J × I × I × Z → B → U → ℝ)
    (hα : ∀ j, ∑ a, α j a = 1) (hF : ∀ c a, ∑ u, F c a u = 1) :
    (z.pull Prod.fst).cost (TrialSampling.kept p α F) = z.cost p :=
  z.cost_pull p Prod.fst _ (TrialSampling.kept_marginal p α F hα hF)

variable (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)

/-- Use a single coordinate for the pair of columns. The summary is
part of the conditioning context and does not contribute to the cost. -/
def columns (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) : Columns (C × D) Unit A X where
  w i := w i.1 * z.τ i.1 i.2
  q i a := z.q i.1 i.2 (a ())
  p i _ := z.p i.1 i.2
  r i _ := r i.1
  fill i _ := z.fill i.1 i.2
  edge i _ a y := z.p i.1 i.2 a * z.fill i.1 i.2 a y
  w_nn i := mul_nonneg (hw _) (z.τ_nn _ _)
  w_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, z.τ_sum, mul_one, hw1]
  q_nn i a := z.q_nn _ _ _
  q_sum i := by
    let : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
    rw [sum_unit]
    exact z.q_sum _ _
  p_nn i _ := z.p_nn _ _
  p_sum i _ := z.p_sum _ _
  fill_nn i _ := z.fill_nn _ _
  fill_sum i _ := z.fill_sum _ _
  supported i a ha := by simpa using z.supported i.1 i.2 (a ()) ha
  condition _ _ _ _ := rfl
  marginal i _ := z.restore _ _

/-- The singleton index introduces no change in relative entropy. -/
theorem columns_cost : (z.columns w hw hw1).cost = z.cost w := by
  unfold Columns.cost cost
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [columns, Columns.reference, kl, sum_unit, mul_assoc]

/-- Since the failure test does not use the discarded summary, it has
the original one-history law once the columns are restored. -/
theorem columns_single (g : C → X → ℝ) :
    (z.columns w hw hw1).single (fun i y => g i.1 (y ())) =
      ∑ c, w c * ∑ y, r c y * g c y := by
  unfold Columns.single
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp [columns, Columns.original, sum_unit, ← Finset.sum_mul, ← Finset.mul_sum, z.τ_sum]

/-- For every test, integrate away the unobserved part of the discarded
history and retain only its summary and columns. -/
theorem columns_retained (t : C × D → (Unit → X) → ℝ) :
    (z.columns w hw hw1).retained t =
      ∑ c, w c * ∑ b, μ c b *
        ∑ y, k c b y * t (c, z.summary c b) (fun _ => y) := by
  unfold Columns.retained
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [z.update]
  rw [z.project c (fun u a => ∑ y, z.fill c u a y * t (c,u) (fun _ => y)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [columns, Columns.average, Columns.updated, sum_unit, mul_assoc]

end Discard

/-- The sampling identity and the factorization of the failure test
give the comparison required by the two-branch upper bound. -/
theorem hasComparison {law : Ω → ℝ} {d : Ω → Bool} {s : Bool} {f : Ω → ℝ}
    {K e B : ℝ} (z : Discard μ k r D A) (w : C → ℝ) (m : Ω → C) (h : Ω → H)
    (x : Ω → X) (g : C → X → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (hlaw : ∀ t : C → H → X → ℝ, (∑ ω, law ω * t (m ω) (h ω) (x ω)) =
      ∑ c, w c * ∑ b, μ c b * ∑ y, k c b y * t c b y)
    (hrep : ∀ ω, 0 < law ω → g (m ω) (x ω) = if d ω = s then 0 else f ω)
    (hg : ∀ c y, 0 ≤ g c y ∧ g c y ≤ K ^ 2)
    (he : (∑ c, w c * ∑ y, r c y * g c y) ≤ e)
    (hB : z.cost w ≤ B) : HasComparison law d s f K e B := by
  refine ⟨C × D, Unit, A, X, inferInstance, inferInstance, inferInstance, inferInstance,
    z.columns w hw hw1, (fun ω => (m ω, z.summary (m ω) (h ω))), (fun ω _ => x ω),
    (fun i y => g i.1 (y ())), ?_, hrep, (fun i y => hg _ _), ?_, ?_⟩
  · intro t
    rw [z.columns_retained]
    exact hlaw (fun c b y => t (c, z.summary c b) (fun _ => y))
  · exact (z.columns_single w hw hw1 g).trans_le he
  · exact (z.columns_cost w hw hw1).trans_le hB

end UniversalClique.ColumnProjection

end
