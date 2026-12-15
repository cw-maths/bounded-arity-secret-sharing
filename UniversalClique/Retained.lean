module

public import UniversalClique.MergeLower
public import UniversalClique.ClippingLoss

/-!
# From the raw one-site information cost to retained overlap

Clip on the full increment before forgetting its extra labels. Passing to the
observed site and averaging over histories preserve total mass. Thus the
one-site KL budget before projection pays for the entire clipping loss.
The privacy comparison is on observed sites after averaging out the history.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Merge

open RelativeEntropy Overlap

/-- A branch law and its reference on full increments D. The observation
map forgets any labels absent from the tested site X. -/
structure Raw (J A I X D : Type) where
  q : J → I → A → D → ℝ
  p : J → I → A → D → ℝ
  obs : J → I → A → D → X

variable {J A B I X V L Z D E : Type}
variable [Fintype J] [Fintype A] [Fintype B] [Fintype I] [Fintype X]
    [Fintype D] [Fintype E]

def Branch.kept (b : Branch J A I X) (base : J → I → X → ℝ) (j : J) (i : I) (x : X) :
    ℝ := base j i x * retained (b.hist j) (b.update j i) (b.tilt j i) x

namespace Raw

variable (r : Raw J A I X D) (b : Branch J A I X) (base : J → I → X → ℝ) (K : ℝ)

def clip (j : J) (i : I) (a : A) (d : D) : ℝ :=
  r.p j i a d * min K (r.q j i a d / r.p j i a d)

/-- One-site distribution before clipping, averaged over this branch's
histories. -/
def full (j : J) (i : I) (x : X) : ℝ :=
  ∑ a, b.hist j a * marginal (r.q j i a) (r.obs j i a) x

def siteCost (j : J) (i : I) : ℝ :=
  ∑ a, b.hist j a * kl (r.q j i a) (r.p j i a)

/-- Sum of the expected divergences over the pool. -/
def cost (w : J → ℝ) : ℝ := ∑ j, w j * ∑ i, r.siteCost b j i

/-- The tilt is the conditional mean of the clipped likelihood under p,
expressed as an equality of masses so null observations cause no division. -/
structure Valid : Prop where
  q_nn : ∀ j i a d, 0 ≤ r.q j i a d
  p_nn : ∀ j i a d, 0 ≤ r.p j i a d
  dom : ∀ j i a d, 0 < r.q j i a d → 0 < r.p j i a d
  q_sum : ∀ j i a, ∑ d, r.q j i a d = 1
  p_sum : ∀ j i a, ∑ d, r.p j i a d = 1
  ref : ∀ j i a x, base j i x * b.update j i a x = marginal (r.p j i a) (r.obs j i a) x
  tilt : ∀ j i a x, marginal (r.p j i a) (r.obs j i a) x * b.tilt j i a x =
    marginal (r.clip K j i a) (r.obs j i a) x

variable {r b base K} (h : r.Valid b base K)
include h

omit [Fintype J] [Fintype I] [Fintype X] in
theorem kept_eq (j : J) (i : I) (x : X) :
    b.kept base j i x = ∑ a, b.hist j a * marginal (r.clip K j i a) (r.obs j i a) x := by
  unfold Branch.kept retained
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← h.tilt, ← h.ref]
  ring

omit [Fintype J] [Fintype I] [Fintype X] in
theorem kept_le (hn : ∀ j a, 0 ≤ b.hist j a) (j : J) (i : I) (x : X) :
    b.kept base j i x ≤ r.full b j i x := by
  rw [kept_eq h]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hn j a)
  apply Finset.sum_le_sum
  intro d _
  split
  · exact RelativeEntropy.retained_le (h.q_nn j i a d) (h.p_nn j i a d)
  · exact le_rfl

omit h in
private theorem total (p : D → ℝ) (f : D → X) :
    (∑ x, marginal p f x) = ∑ d, p d := by
  simpa only [mul_one] using marginal_sum p f (fun _ => 1)

omit [Fintype J] [Fintype I] in
/-- Projection onto a smaller alphabet preserves the loss, even if the
omitted labels carry additional information about the branch. -/
theorem site_loss (hn : ∀ j a, 0 ≤ b.hist j a) (h1 : ∀ j, ∑ a, b.hist j a = 1)
    (hK : 1 < K) (j : J) (i : I) :
    loss (r.full b j i) (b.kept base j i) * Real.log K ≤ r.siteCost b j i + 1 := by
  have hs (a : A) :
      (1 - ∑ d, r.clip K j i a d) * Real.log K ≤ kl (r.q j i a) (r.p j i a) + 1 :=
    (le_div_iff₀ (Real.log_pos hK)).mp (clipping_loss (h.q_nn j i a) (h.p_nn j i a)
      (h.dom j i a) (h.q_sum j i a) (h.p_sum j i a) hK)
  have hg := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hs a) (hn j a)
  simp only [← mul_assoc, mul_sub, mul_add, mul_one, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h1] at hg
  unfold loss full siteCost
  simp_rw [kept_eq h]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (γ := X)]
  simpa only [← Finset.mul_sum, total, h.q_sum, mul_one, h1] using hg

theorem mean_loss {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hn : ∀ j a, 0 ≤ b.hist j a) (h1 : ∀ j, ∑ a, b.hist j a = 1)
    {C : ℝ} (hK : 1 < K) (hc : r.cost b w ≤ (Fintype.card I : ℝ) * C) :
    (∑ j, w j * ∑ i, loss (r.full b j i) (b.kept base j i)) ≤
      (Fintype.card I : ℝ) * (C + 1) / Real.log K := by
  rw [le_div_iff₀ (Real.log_pos hK)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      site_loss h hn h1 hK j i) (hw j)
  simp only [← Finset.sum_mul, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, mul_add, hw1, one_mul] at hs
  unfold cost at hc
  linarith only [hs, hc]

end Raw

namespace Experiment

variable {m : Experiment J A B I X V L Z} {K C₀ C₁ ε : ℝ}
  {r : Raw J A I X D} {s : Raw J B I X E}

/-- Pre-clipping singleton overlap on average. For normalized laws this
means the average total variation distance is at most ε. -/
def Privacy (m : Experiment J A B I X V L Z) (r : Raw J A I X D) (s : Raw J B I X E)
    (ε : ℝ) : Prop :=
  (Fintype.card I : ℝ) * (1 - ε) ≤
    ∑ j, m.w j * ∑ i, common (r.full m.first j i) (s.full m.second j i)

/-- The overlap hypothesis of `pair_lower` from the raw information
budgets and pre-clipping privacy. -/
theorem retained_overlap [Fintype Z] (v : m.Valid K) (hK : 1 < K)
    (hr : r.Valid m.first m.base K) (hs : s.Valid m.second m.base K)
    (hpriv : m.Privacy r s ε)
    (h₀ : r.cost m.first m.w ≤ (Fintype.card I : ℝ) * C₀)
    (h₁ : s.cost m.second m.w ≤ (Fintype.card I : ℝ) * C₁) :
    (Fintype.card I : ℝ) * (1 - ε - (C₀ + C₁ + 2) / Real.log K) ≤
      ∑ j, m.w j * ∑ i, m.overlap j i := by
  have hl := Raw.mean_loss hr v.w_nn v.w_sum v.h₀ v.sum₀ hK h₀
  have hu := Raw.mean_loss hs v.w_nn v.w_sum v.h₁ v.sum₁ hK h₁
  have hc := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      common_sub_loss_le _ _ _ _ (Raw.kept_le hr v.h₀ j i) (Raw.kept_le hs v.h₁ j i)) (v.w_nn j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add] at hc
  unfold Privacy at hpriv
  refine le_trans ?_ hc
  simp only [div_eq_mul_inv] at hl hu ⊢
  linarith only [hl, hu, hpriv]

end Experiment
end UniversalClique.Merge
