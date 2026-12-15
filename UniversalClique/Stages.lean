module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Information charged to the stage selectors

The finite deterministic part of (12) in the universal-clique argument.
`H i A` represents the expected entropy of the observations in A
conditioned on the selected guards and the helper endpoint of law i.
The argument uses all the data and *all* selectors in the outer telescope.
The observations counted at a particular stage contain only that selector.

The proof below is conditional on the marginal endpoint laws, the bound on
the initial entropy and the estimate on the good-event probability. It
does not assert that a given physical scheme meets these hypotheses.
-/

@[expose] public section

namespace UniversalClique.Stages

open Finset

variable {α : Type*}

/-- A nested coupling of the two endpoint laws makes their difference
    monotone in the set of observations, by submodularity. The weights
    need only be nonnegative. -/
theorem monotone_loss_of_coupling [DecidableEq α] {Ω : Type*} [Fintype Ω]
    (h P Q : Finset α → ℝ) (w : Ω → ℝ) (lo hi : Ω → Finset α)
    (hmono : Monotone h)
    (hsub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B)
    (hw : ∀ x, 0 ≤ w x) (hnested : ∀ x, lo x ⊆ hi x)
    (hl : ∀ A, P A = ∑ x, w x * (h (A ∪ lo x) - h (lo x)))
    (hu : ∀ A, Q A = ∑ x, w x * (h (A ∪ hi x) - h (hi x))) :
    Monotone (fun A => P A - Q A) := by
  intro A B hAB
  change A ⊆ B at hAB
  change P A - Q A ≤ P B - Q B
  rw [hl, hu, hl, hu, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  have hn := hnested x
  have h₁ : A ∪ lo x ⊆ (B ∪ lo x) ∩ (A ∪ hi x) :=
    subset_inter (union_subset_union hAB (Subset.refl _))
      (union_subset_union (Subset.refl _) hn)
  have h₂ : B ∪ hi x ⊆ (B ∪ lo x) ∪ (A ∪ hi x) :=
    union_subset_union (subset_union_left) (subset_union_right)
  linarith only [hmono h₁, hmono h₂, hsub (B ∪ lo x) (A ∪ hi x)]

/-- The expected reduction in entropy of A across one helper step. -/
noncomputable def loss (H : ℕ → Finset α → ℝ) (i : ℕ) (A : Finset α) : ℝ :=
  H i A - H (i + 1) A

/-- Price of role p in group j at stage i. Each of the two parenthesized
    differences represents a conditional entropy by the chain rule. -/
noncomputable def charge (H : ℕ → Finset α → ℝ) (V : ℕ → ℕ → ℕ → Finset α)
    (i j p : ℕ) : ℝ :=
  (H i (V i j (p + 1)) - H i (V i j p)) -
    (H (i + 1) (V i j (p + 1)) - H (i + 1) (V i j p))

private theorem telescope (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range n, (f (j + 1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- A complete group of roles charges exactly the increase in loss from
    the start of the group to the next starting point. -/
theorem sum_group (b i j : ℕ)
    (H : ℕ → Finset α → ℝ) (V : ℕ → ℕ → ℕ → Finset α)
    (hjoin : V i j b = V i (j + 1) 0) :
    (∑ p ∈ range b, charge H V i j p) =
      loss H i (V i (j + 1) 0) - loss H i (V i j 0) := by
  calc
    _ = ∑ p ∈ range b, (loss H i (V i j (p + 1)) - loss H i (V i j p)) := by
      refine sum_congr rfl fun p _ => ?_
      unfold charge loss
      ring
    _ = _ := by rw [telescope b (fun p => loss H i (V i j p)), hjoin]

/-- The combined charges over roles, groups and stages for one fixed
    choice of offsets. The set F includes every selector and data site.
    The left side uses a separate set of prefixes V at each stage. -/
theorem sum_stages (b L t : ℕ) (F : Finset α)
    (H : ℕ → Finset α → ℝ) (V : ℕ → ℕ → ℕ → Finset α)
    (hjoin : ∀ i < t, ∀ j < L, V i j b = V i (j + 1) 0)
    (hfull : ∀ i < t, V i L 0 ⊆ F)
    (hmono : ∀ i < t, Monotone (loss H i))
    (hempty : ∀ i ≤ t, H i ∅ = 0) :
    (∑ i ∈ range t, ∑ j ∈ range L, ∑ p ∈ range b, charge H V i j p) ≤
      H 0 F - H t F := by
  calc
    _ ≤ ∑ i ∈ range t, loss H i F := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hzero : loss H i ∅ = 0 := by
        rw [loss, hempty i (by omega), hempty (i + 1) (by omega), sub_zero]
      have hstart : 0 ≤ loss H i (V i 0 0) := by
        rw [← hzero]
        exact hmono i hi' (empty_subset _)
      calc
        _ = ∑ j ∈ range L,
            (loss H i (V i (j + 1) 0) - loss H i (V i j 0)) :=
          sum_congr rfl fun j hj => sum_group b i j H V (hjoin i hi' j (mem_range.mp hj))
        _ = loss H i (V i L 0) - loss H i (V i 0 0) :=
          telescope L (fun j => loss H i (V i j 0))
        _ ≤ loss H i (V i L 0) := sub_le_self _ hstart
        _ ≤ loss H i F := hmono i hi' (hfull i hi')
    _ = _ := by
      unfold loss
      simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm] using
        telescope t (fun i => -H i F)

/-- Sum the individual price bounds after averaging over offsets, stages
    and groups and paying the single factor 1/P for the good event. -/
theorem stage_price_bound {σ : Type*} [Fintype σ] [Nonempty σ]
    (b L t : ℕ) (hL : 0 < L) (ht : 0 < t)
    (P W : ℝ) (hP : 0 < P) (D : ℕ → ℝ) (F : Finset α)
    (H : σ → ℕ → Finset α → ℝ) (V : σ → ℕ → ℕ → ℕ → Finset α)
    (hjoin : ∀ s i, i < t → ∀ j < L, V s i j b = V s i (j + 1) 0)
    (hfull : ∀ s i, i < t → V s i L 0 ⊆ F)
    (hmono : ∀ s i, i < t → Monotone (loss (H s) i))
    (hempty : ∀ s i, i ≤ t → H s i ∅ = 0)
    (hcost : ∀ s, H s 0 F - H s t F ≤ W)
    (hD : ∀ p < b, D p ≤ (∑ s, ∑ i ∈ range t, ∑ j ∈ range L, charge (H s) (V s) i j p) /
        (Fintype.card σ * ((t : ℝ) * L * P))) :
    (∑ p ∈ range b, D p) ≤ W / ((t : ℝ) * L * P) := by
  let n := (Fintype.card σ : ℝ)
  let m := (t : ℝ) * L * P
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := σ))
  have hm : 0 < m := by unfold m; positivity
  have hnm := mul_pos hn hm
  apply (le_div_iff₀ hm).2
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, mul_comm n, mul_assoc]
  calc
    _ ≤ ∑ p ∈ range b, ∑ s, ∑ i ∈ range t, ∑ j ∈ range L, charge (H s) (V s) i j p := by
      rw [sum_mul]
      exact sum_le_sum fun p hp => (le_div_iff₀ hnm).mp (hD p (mem_range.mp hp))
    _ = ∑ s, ∑ i ∈ range t, ∑ j ∈ range L, ∑ p ∈ range b, charge (H s) (V s) i j p := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ _s : σ, W := sum_le_sum fun s _ =>
      (sum_stages b L t F (H s) (V s) (hjoin s) (hfull s) (hmono s) (hempty s)).trans (hcost s)
    _ = n * W := by simp [n]

/-- Arithmetic in (12), with t = bL/2 and N = 15bL/2. -/
theorem stage_constant (b L t : ℕ) (hL : 0 < L) (ht : 0 < t) (htb : 2 * t = b * L)
    (P C W : ℝ) (hP : (1 / 2 : ℝ) ≤ P) (hC : 0 ≤ C)
    (hW : W = C * ((15 / 2 : ℝ) * b * L) ^ 2) :
    W / ((t : ℝ) * L * P) ≤ 225 * b * C := by
  have hP' : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have htb' : (2 : ℝ) * t = b * (L : ℝ) := by exact_mod_cast htb
  apply (div_le_iff₀ (by positivity)).2
  calc
    W = 225 * b * C * (((b : ℝ) * L / 2) * L * (1 / 2)) := by rw [hW]; ring
    _ = 225 * b * C * ((t : ℝ) * L * (1 / 2)) := by rw [← htb']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by positivity))
      (by positivity)

end UniversalClique.Stages
