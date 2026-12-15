module

public import UniversalClique.DisjointBanks
public import UniversalClique.ColumnProjection

/-!
# Sampling a pair with one or both outside banks updated

A pair draw starts with the partition, the two tested indices and their
internal record. Given this draw, each history updates its own two
external records, independently of the other history. The decoder sees
the tested records but does not learn which histories were drawn.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open Merge TrialSampling ColumnProjection

abbrev Draw (J I Z : Type) := J × I × I × Z

variable {J I Y V L Z A B U W D E : Type}
  [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U] [Fintype W]

namespace Bank

variable (g : Bank J I V A U) (c : Core J I Y V L Z)

/-- Two fresh arm records with the same history, one at each tested site. -/
def after (z : Draw J I Z) (a : A) (u : U × U) : ℝ :=
  let (j,i,k,x) := z
  g.post j i a (c.vertex j i (c.left j i k x)) u.1 *
  g.post j k a (c.vertex j k (c.right j i k x)) u.2

def before (z : Draw J I Z) (u : U × U) : ℝ :=
  let (j,i,k,x) := z
  g.prior j i (c.vertex j i (c.left j i k x)) u.1 *
  g.prior j k (c.vertex j k (c.right j i k x)) u.2

omit [Fintype J] in
theorem after_sum (z : Draw J I Z) (a : A) : ∑ u, g.after c z a u = 1 := by
  rcases z with ⟨j,i,k,x⟩
  simp only [Fintype.sum_prod_type, after, ← Finset.mul_sum, g.post_sum, mul_one]

/-- The only inputs from a discarded history are the summary and
the two columns. An explicit instance is built from external kernels. -/
abbrev Columns (T O : Type) [Fintype T] [Fintype O] :=
  Discard (fun z : Draw J I Z => g.hist z.1) (g.after c) (g.before c) T O

end Bank

namespace Plan

variable (b : Plan J I Y V L Z A B U W)
variable [Fintype I] [DecidableEq I]

def draw (x : Draw J I Z) : ℝ :=
  let (j,i,k,z) := x
  if i = k then 0 else
    b.w j * b.core.pair j i k z / ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))

theorem draw_nn (hn : 1 < (Fintype.card I : ℝ)) (x : Draw J I Z) : 0 ≤ b.draw x := by
  obtain ⟨j,i,k,z⟩ := x
  simp only [draw]
  split
  · exact le_rfl
  next h =>
    exact div_nonneg (mul_nonneg (b.prob _) ((b.core.coupling j i k h).nonneg z))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn.le))

variable [Fintype D] [Fintype E] (r : Raw J A I (Site Y U W) D)
  (s : Raw J B I (Site Y U W) E) (K : ℝ)

theorem factor (j : J) (a : A) (t : B) (i k : I) (z : Z) (u : U × U) (w : W × W) :
    (b.experiment r s K).law ((j,a,t),i,k,z,u,w) =
      b.draw (j,i,k,z) * (b.first.hist j a * b.second.hist j t) *
        (b.first.after b.core (j,i,k,z) a u * b.second.after b.core (j,i,k,z) t w) := by
  by_cases h : i = k
  · simp [Experiment.law, draw, h]
  simp only [Experiment.law, Experiment.weight, draw, ite_eq_right h, experiment, Raw.branch,
    BankCoupling.pair, Bank.after]
  ring

/-- Keep the first history and draw the other bank independently from
its original law. The expression is the one-history weighted failure. -/
def failure₀ (d : Draw J I Z → U × U → W × W → Bool)
    (c : Kept J I Z A (U × U)) (w : W × W) : ℝ :=
  let ((j,i,k,z),a,u) := c
  let f := (r.branch K b.first.hist b.density₀).tilt
  if d (j,i,k,z) u w = false then 0 else
    f j i a (b.core.left j i k z, u.1, w.1) * f j k a (b.core.right j i k z, u.2, w.2)

def failure₁ (d : Draw J I Z → U × U → W × W → Bool)
    (c : Kept J I Z B (W × W)) (u : U × U) : ℝ :=
  let ((j,i,k,z),t,w) := c
  let f := (s.branch K b.second.hist b.density₁).tilt
  if d (j,i,k,z) u w = true then 0 else
    f j i t (b.core.left j i k z, u.1, w.1) * f j k t (b.core.right j i k z, u.2, w.2)

def error₀ (d : Draw J I Z → U × U → W × W → Bool) : ℝ :=
  ∑ c, kept b.draw b.first.hist (b.first.after b.core) c *
    ∑ w, b.second.before b.core c.1 w * b.failure₀ r K d c w

def error₁ (d : Draw J I Z → U × U → W × W → Bool) : ℝ :=
  ∑ c, kept b.draw b.second.hist (b.second.after b.core) c *
    ∑ u, b.first.before b.core c.1 u * b.failure₁ s K d c u

/-- The same decoder in both experiments. -/
def decode (d : Draw J I Z → U × U → W × W → Bool)
    (ω : Trial J A B I (Pair Z U W)) : Bool :=
  let ((j,_,_),i,k,z,u,w) := ω
  d (j,i,k,z) u w

variable {b r s K} {T O : Type} [Fintype T] [Fintype O]
  (v : (b.experiment r s K).Valid K) (hn : 1 < (Fintype.card I : ℝ))
  (d : Draw J I Z → U × U → W × W → Bool) {e M : ℝ}

open MergeUpper

include v hn

theorem comparison₀ (col : b.second.Columns b.core T O)
    (he : b.error₀ r K d ≤ e) (hm : col.cost b.draw ≤ M) :
    HasComparison (b.experiment r s K).law (decode d) false (b.experiment r s K).f₀ K e M := by
  have hl := TrialSampling.first _ _ _ _ _ _ (b.factor r s K)
  refine hasComparison (col.pull Prod.fst) (kept b.draw b.first.hist (b.first.after b.core))
    keep₀ drop₀ arms₀ (b.failure₀ r K d) ?_ ?_ hl ?_ ?_ he ?_
  · rintro ⟨⟨j,i,k,z⟩,a,x⟩
    exact mul_nonneg (mul_nonneg (b.draw_nn hn _) (b.first.hist_nn _ _))
      (mul_nonneg (b.first.post_nn _ _ _ _ _) (b.first.post_nn _ _ _ _ _))
  · apply TrialSampling.norm b.draw b.first.hist b.second.hist (b.first.after b.core)
      (b.second.after b.core) b.second.hist_sum (b.second.after_sum b.core)
    rw [← hl (fun _ _ _ => 1)]
    simpa only [mul_one] using Experiment.law_sum v hn
  · rintro ⟨⟨j,a,t⟩,i,k,z,u,w⟩ _
    rfl
  · rintro ⟨⟨j,i,k,z⟩,a,u⟩ w
    simp only [failure₀]
    split
    · exact ⟨le_rfl, sq_nonneg _⟩
    · exact Experiment.product_bound (v.f₀ _ _ _ _) (v.f₀ _ _ _ _)
  · exact (col.cost_kept b.draw b.first.hist (b.first.after b.core) b.first.hist_sum
      (b.first.after_sum b.core)).trans_le hm

theorem comparison₁ (col : b.first.Columns b.core T O)
    (he : b.error₁ s K d ≤ e) (hm : col.cost b.draw ≤ M) :
    HasComparison (b.experiment r s K).law (decode d) true (b.experiment r s K).f₁ K e M := by
  have hl := TrialSampling.second _ _ _ _ _ _ (b.factor r s K)
  refine hasComparison (col.pull Prod.fst) (kept b.draw b.second.hist (b.second.after b.core))
    keep₁ drop₁ arms₁ (b.failure₁ s K d) ?_ ?_ hl ?_ ?_ he ?_
  · rintro ⟨⟨j,i,k,z⟩,t,x⟩
    exact mul_nonneg (mul_nonneg (b.draw_nn hn _) (b.second.hist_nn _ _))
      (mul_nonneg (b.second.post_nn _ _ _ _ _) (b.second.post_nn _ _ _ _ _))
  · apply TrialSampling.norm b.draw b.second.hist b.first.hist (b.second.after b.core)
      (b.first.after b.core) b.first.hist_sum (b.first.after_sum b.core)
    rw [← hl (fun _ _ _ => 1)]
    simpa only [mul_one] using Experiment.law_sum v hn
  · rintro ⟨⟨j,a,t⟩,i,k,z,u,w⟩ _
    rfl
  · rintro ⟨⟨j,i,k,z⟩,t,w⟩ u
    simp only [failure₁]
    split
    · exact ⟨le_rfl, sq_nonneg _⟩
    · exact Experiment.product_bound (v.f₁ _ _ _ _) (v.f₁ _ _ _ _)
  · exact (col.cost_kept b.draw b.second.hist (b.second.after b.core) b.second.hist_sum
      (b.second.after_sum b.core)).trans_le hm

end Plan
end UniversalClique.Disjoint
