module

public import Std
public import Lean.Elab.Tactic.Omega

/-!
# Positive block sizes with prescribed sums over supersets

An observed family is enumerated without repetitions. Its strict-superset test
increases cardinality, and its cardinalities lie between `lower` and `upper`.
The enumeration can be in any order. The implementation recurses on the depth
`upper - size x`. It therefore assigns every strict superset's weight first.

The main theorem `allocation` gives positivity, the full sum over weak
supersets, and the total budget. No transitivity assumption or choice of
an inclusion ordering is needed. Only the increase in size is used.
-/

@[expose] public section

namespace WidthBarrier.Allocation

universe u

/-- Sum a natural-valued weight on a list of labels. -/
def tally {α : Type u} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + tally ys f

private theorem tally_le {α : Type u} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x, f x ≤ b) : tally xs f ≤ xs.length * b := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    calc
      f x + tally xs f ≤ b + xs.length * b := Nat.add_le_add (h x) ih
      _ = (x :: xs).length * b := by simp [Nat.succ_mul, Nat.add_comm]

/-- The type of labels is the finite collection of observed middle coalitions.
For a concrete family, `proper x y` tests whether `x` is a proper subset of `y`. -/
structure Family (α : Type u) where
  observed : List α
  nodup : observed.Nodup
  covers : ∀ x, x ∈ observed
  lower : Nat
  upper : Nat
  m : Nat
  length_le : observed.length ≤ m
  size : α → Nat
  size_range : ∀ x, lower ≤ size x ∧ size x ≤ upper
  proper : α → α → Bool
  size_lt : ∀ x y, proper x y = true → size x < size y

namespace Family

variable {α : Type u} (P : Family α)

def depth (x : α) := P.upper - P.size x

def target (x : α) := (P.m + 1) ^ P.depth x

theorem depth_lt {x y : α} (h : P.proper x y = true) : P.depth y < P.depth x := by
  have hs := P.size_lt x y h
  have hu := (P.size_range y).2
  unfold depth
  omega

/-- Each label receives the residual left after assigning its proper supersets. -/
def weight (x : α) : Nat :=
  P.target x - tally P.observed
    (fun y => if _h : P.proper x y = true then weight y else 0)
termination_by P.depth x
decreasing_by exact P.depth_lt _h

def properTotal (x : α) : Nat :=
  tally P.observed (fun y => if P.proper x y = true then P.weight y else 0)

theorem weight_eq (x : α) : P.weight x = P.target x - P.properTotal x := by
  rw [weight]
  rfl

theorem weight_le (x : α) : P.weight x ≤ P.target x := by
  rw [P.weight_eq]
  exact Nat.sub_le _ _

/-- At positive depth, every proper superset has a target smaller by a factor
of at least `m+1`. At depth zero there are no proper supersets. -/
theorem properTotal_lt (x : α) : P.properTotal x < P.target x := by
  cases hx : P.depth x with
  | zero =>
    have hzero : ∀ y : α, (if P.proper x y = true then P.weight y else 0) ≤ 0 := by
      intro y
      split
      next h =>
        have hd := P.depth_lt h
        omega
      next => exact Nat.le_refl 0
    have h := tally_le P.observed _ 0 hzero
    simpa [properTotal, target, hx] using h
  | succ k =>
    let a := (P.m + 1)^k
    have hsite : ∀ y : α, (if P.proper x y = true then P.weight y else 0) ≤ a := by
      intro y
      split
      next h =>
        have hd := P.depth_lt h
        exact Nat.le_trans (P.weight_le y)
          (Nat.pow_le_pow_right (Nat.succ_pos P.m) (by omega : P.depth y ≤ k))
      next => exact Nat.zero_le _
    have hsum := tally_le P.observed _ a hsite
    have ha : 0 < a := Nat.pow_pos (Nat.succ_pos P.m)
    calc
      P.properTotal x ≤ P.observed.length * a := hsum
      _ ≤ P.m * a := Nat.mul_le_mul_right _ P.length_le
      _ < (P.m + 1) * a := by
        rw [Nat.succ_mul]
        omega
      _ = P.target x := by simp [target, hx, a, Nat.pow_succ']

theorem positive (x : α) : 0 < P.weight x := by
  rw [P.weight_eq]
  exact Nat.sub_pos_of_lt (P.properTotal_lt x)

/-- Residual plus inherited block sizes equals the requested codimension. -/
theorem weight_add_properTotal (x : α) :
    P.weight x + P.properTotal x = P.target x := by
  rw [P.weight_eq]
  exact Nat.sub_add_cancel (Nat.le_of_lt (P.properTotal_lt x))

theorem total_le :
    tally P.observed P.weight ≤ P.m * (P.m + 1)^(P.upper - P.lower) := by
  have hsite (x : α) : P.weight x ≤ (P.m + 1)^(P.upper - P.lower) := by
    have hl := (P.size_range x).1
    apply Nat.le_trans (P.weight_le x)
    apply Nat.pow_le_pow_right (Nat.succ_pos P.m)
    unfold depth
    omega
  exact Nat.le_trans (tally_le P.observed _ _ hsite)
    (Nat.mul_le_mul_right _ P.length_le)

private theorem tally_only {β : Type u} [DecidableEq β] (s : List β)
    (x : β) (b : Nat) (hn : s.Nodup) :
    tally s (fun y => if y = x then b else 0) = if x ∈ s then b else 0 := by
  induction s with
  | nil => simp [tally]
  | cons y ys ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hy : y = x
    · subst y
      simp [tally, ih hn'.2, hn'.1]
    · have hxy := Ne.symm hy
      simp [tally, hy, hxy, ih hn'.2]

private theorem tally_add {β : Type u} (s : List β) (f g : β → Nat) :
    tally s (fun x => f x + g x) = tally s f + tally s g := by
  induction s with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc, Nat.add_left_comm]

/-- The sum over actual weak supersets (the equal label and the proper ones). -/
theorem superset_sum [DecidableEq α] (x : α) :
    tally P.observed (fun y => if y = x ∨ P.proper x y = true then P.weight y else 0)
      = P.target x := by
  have hirr : P.proper x x ≠ true := by
    intro h
    exact (Nat.lt_irrefl _) (P.size_lt x x h)
  have splitSum :
      (fun y => if y = x ∨ P.proper x y = true then P.weight y else 0) =
      (fun y => (if y = x then P.weight x else 0) +
        (if P.proper x y = true then P.weight y else 0)) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [hirr]
    · simp [hy]
  rw [splitSum, tally_add, tally_only _ _ _ P.nodup, ite_eq_left (P.covers x)]
  exact P.weight_add_properTotal x

/-- Full certificate for the block lengths of one observed family. -/
theorem allocation [DecidableEq α] :
    (∀ x, 0 < P.weight x ∧ P.weight x ≤ P.target x) ∧
    (∀ x, tally P.observed
      (fun y => if y = x ∨ P.proper x y = true then P.weight y else 0) = P.target x) ∧
    tally P.observed P.weight ≤ P.m * (P.m + 1)^(P.upper - P.lower) :=
  ⟨fun x => ⟨P.positive x, P.weight_le x⟩, P.superset_sum, P.total_le⟩

end Family

end WidthBarrier.Allocation
