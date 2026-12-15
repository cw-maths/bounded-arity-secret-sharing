module

public import UniversalClique.MessageBudget
public import UniversalClique.Stages

/-!
# A finite sample for the two helper banks

One label per bank and stage suffices. We use the same success event at
all stages. Keeping every overall occupancy strictly below the depth leaves
room for the middle step for every possible requested address.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset PhysicalBudget

variable {k : ℕ}

abbrev Sample (k : ℕ) := (Bool × Stage k) → Label k

def count (w : Sample k) (b : Bool) (z : Label k) : ℕ :=
  ∑ i : Stage k, if w (b,i) = z then 1 else 0

def good (k : ℕ) : Finset (Sample k) :=
  univ.filter (fun w => ∀ b z, count w b z < depth k)

def level (n : ℕ) (w : Sample k) (b : Bool) (z : Label k) : ℤ :=
  (depth k : ℤ) + ∑ i : Stage k, if w (b,i) = z then
    (if i.val < n then (1 : ℤ) else -1) else 0

def center (i : Stage k) (w : Sample k) (b : Bool) (z : Label k) : ℤ :=
  (depth k : ℤ) + ∑ r ∈ univ.erase i, if w (b,r) = z then
    (if r.val < i.val then (1 : ℤ) else -1) else 0

def fill (v : Label k → ℤ) : Finset (Helper k) :=
  univ.filter (fun x => (x.2.val : ℤ) < v x.1)

def banks (H : Bool → Finset (Helper k)) : Finset (Participant k) :=
  (H false).image (helper false) ∪ (H true).image (helper true)

def endpoint (n : ℕ) (w : Sample k) := banks (fun b => fill (level n w b))

def priorView (s : Row k → Offset k) (π : Equiv.Perm (Row k))
    (i : Stage k) (j : Offset k) (r : Row k) :=
  prior s j ∪ univ.image (fun p => guardAt p (s p)) ∪ {selector i} ∪
    ((Prefix.first (rows k) r.val).map π.toEmbedding).image (site s j)

noncomputable def tally (H : Finset (Participant k) → ℝ) (s : Row k → Offset k)
    (π : Equiv.Perm (Row k)) (w : Sample k) (i : Stage k) (j : Offset k) (r : Row k) : ℝ :=
  let B := priorView s π i j r
  let x := site s j (π r)
  (H (insert x (B ∪ endpoint i.val w)) - H (B ∪ endpoint i.val w)) -
    (H (insert x (B ∪ endpoint (i.val+1) w)) - H (B ∪ endpoint (i.val+1) w))

theorem banks_mono {A B : Bool → Finset (Helper k)} (h : ∀ b, A b ⊆ B b) :
    banks A ⊆ banks B :=
  union_subset_union (image_mono _ (h false)) (image_mono _ (h true))

theorem fill_mono {v v' : Label k → ℤ} (h : ∀ z, v z ≤ v' z) : fill v ⊆ fill v' :=
  fun x hx => mem_filter.mpr ⟨mem_univ x, lt_of_lt_of_le (mem_filter.mp hx).2 (h x.1)⟩

theorem endpoint_mono (i : Stage k) (w : Sample k) :
    endpoint i.val w ⊆ endpoint (i.val+1) w := by
  apply banks_mono
  intro b
  apply fill_mono
  intro z
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  split_ifs <;> omega

end UniversalClique.Walk
