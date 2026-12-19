module

public import BoundedArity.Band.Allocation
public import BoundedArity.Band.Profile
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup

/-!
# Block lengths for the middle sets observed by a grouped test

The family comprises the distinct physical unions of arbitrary groups whose
sizes lie in the specified interval. Groups may coincide or overlap. The
constructor `observedMiddleAllocation` specializes the size-recursive allocation
to this family and gives all three conclusions as ordinary finite-set sums.
-/

@[expose] public section

namespace BoundedArity.Band

open WidthBarrier.Allocation

variable {P G : Type*} [DecidableEq P] [Fintype G]

/-- Distinct unions of the physical parts of groups. -/
def observedUnions (B : G → Finset P) : Finset (Finset P) :=
  Finset.univ.image (physicalUnion B)

@[simp] theorem mem_observedUnions {B : G → Finset P} {U : Finset P} :
    U ∈ observedUnions B ↔ ∃ I : Finset G, physicalUnion B I = U := by
  simp [observedUnions]

theorem observedUnions_card_le (B : G → Finset P) (r : ℕ)
    (h : Fintype.card G ≤ r) : (observedUnions B).card ≤ unionBudget r := by
  calc
    _ ≤ (Finset.univ : Finset (Finset G)).card := Finset.card_image_le
    _ = 2 ^ Fintype.card G := by simp
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h

/-- The (distinct) observed unions of middle size. -/
def middleSets (B : G → Finset P) (lo hi : ℕ) : Finset (Finset P) :=
  (observedUnions B).filter (fun U => lo ≤ U.card ∧ U.card ≤ hi)

@[simp] theorem mem_middleSets {B : G → Finset P} {lo hi : ℕ} {U : Finset P} :
    U ∈ middleSets B lo hi ↔ U ∈ observedUnions B ∧ lo ≤ U.card ∧ U.card ≤ hi := by
  simp only [middleSets, Finset.mem_filter]

theorem middleSets_card_le (B : G → Finset P) (r lo hi : ℕ)
    (h : Fintype.card G ≤ r) : (middleSets B lo hi).card ≤ unionBudget r :=
  le_trans (Finset.card_filter_le _ _) (observedUnions_card_le B r h)

/-- Zero extension gives a function on all physical coalitions. Membership in
`M` is required only for the positive weights and the prescribed codimensions. -/
structure MiddleAllocation (M : Finset (Finset P)) (r lo hi : ℕ) where
  weight : Finset P → ℕ
  zero_off : ∀ V ∉ M, weight V = 0
  positive : ∀ V ∈ M, 0 < weight V
  le_codimension : ∀ V ∈ M, weight V ≤ codimension r hi V.card
  supersets : ∀ U ∈ M,
    (∑ V ∈ M with U ⊆ V, weight V) = codimension r hi U.card
  total : (∑ V ∈ M, weight V) ≤ unionBudget r * codimension r hi lo

theorem tally_list_eq_sum {β : Type*} [DecidableEq β] (s : List β)
    (f : β → ℕ) (h : s.Nodup) : tally s f = ∑ x ∈ s.toFinset, f x := by
  induction s with
  | nil => simp [tally]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    have hx : x ∉ xs.toFinset := by simpa using hn.1
    simp [tally, List.toFinset_cons, Finset.sum_insert hx, ih hn.2]

theorem tally_toList {β : Type*} [DecidableEq β] (s : Finset β)
    (f : β → ℕ) : tally s.toList f = ∑ x ∈ s, f x := by
  simpa only [Finset.toList_toFinset] using tally_list_eq_sum s.toList f s.nodup_toList

/-- Build block lengths on any given physical middle family satisfying the
size and count bounds. Equality of labels represents equality of coalitions. -/
noncomputable def allocateMiddleFamily (M : Finset (Finset P)) (r lo hi : ℕ)
    (hcard : M.card ≤ unionBudget r)
    (hrange : ∀ U ∈ M, lo ≤ U.card ∧ U.card ≤ hi) : MiddleAllocation M r lo hi := by
  classical
  let F : Family M := {
    observed := (Finset.univ : Finset M).toList
    nodup := Finset.nodup_toList _
    covers := by simp
    lower := lo
    upper := hi
    m := unionBudget r
    length_le := by simpa using hcard
    size := fun v => v.val.card
    size_range := fun v => hrange v.val v.property
    proper := fun x y => decide (x.val ⊂ y.val)
    size_lt := by
      intro x y h
      exact Finset.card_lt_card (of_decide_eq_true h)
  }
  let w (V : Finset P) := if h : V ∈ M then F.weight ⟨V, h⟩ else 0
  have hw (v : M) : w v.val = F.weight v := by simp [w, v.property]
  have bridge (f : Finset P → ℕ) :
      tally F.observed (fun v => f v.val) = ∑ V ∈ M, f V := by
    change tally (Finset.univ : Finset M).toList _ = _
    rw [tally_toList]
    exact Finset.sum_coe_sort M f
  have hsup (x y : M) : (y = x ∨ F.proper x y = true) ↔ x.val ⊆ y.val := by
    change (y = x ∨ decide (x.val ⊂ y.val) = true) ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro (rfl | h)
      · exact Finset.Subset.rfl
      · exact h.le
    · intro h
      obtain hlt | heq := lt_or_eq_of_le h
      · exact Or.inr hlt
      · exact Or.inl (Subtype.ext heq.symm)
  refine { weight := w, zero_off := ?_, positive := ?_, le_codimension := ?_,
           supersets := ?_, total := ?_ }
  · intro V hV
    simp [w, hV]
  · intro V hV
    simpa only [w, dite_eq_left hV] using F.positive ⟨V, hV⟩
  · intro V hV
    simpa only [w, dite_eq_left hV, Family.target, Family.depth, F, codimension] using F.weight_le ⟨V, hV⟩
  · intro U hU
    let x : M := ⟨U, hU⟩
    calc
      (∑ V ∈ M with U ⊆ V, w V) = ∑ V ∈ M, if U ⊆ V then w V else 0 :=
        Finset.sum_filter _ _
      _ = tally F.observed (fun y => if U ⊆ y.val then w y.val else 0) :=
        (bridge (fun V => if U ⊆ V then w V else 0)).symm
      _ = tally F.observed (fun y => if y = x ∨ F.proper x y = true then F.weight y else 0) := by
        apply congrArg (tally F.observed)
        funext y
        by_cases h : U ⊆ y.val
        · have hy := (hsup x y).2 h
          simp only [ite_eq_left h, ite_eq_left hy, hw]
        · have hy : ¬ (y = x ∨ F.proper x y = true) := fun he => h ((hsup x y).1 he)
          simp only [ite_eq_right h, ite_eq_right hy]
      _ = codimension r hi U.card := F.superset_sum x
  · calc
      (∑ V ∈ M, w V) = tally F.observed (fun v => w v.val) := (bridge w).symm
      _ = tally F.observed F.weight := congrArg (tally F.observed) (funext hw)
      _ ≤ unionBudget r * codimension r hi lo := F.total_le

/-- The allocation for the actual middle unions of any grouping of arity at
most `r`. In particular its `supersets` and `total` fields are the two sums in
the paper's block allocation lemma. -/
noncomputable def observedMiddleAllocation (B : G → Finset P) (r lo hi : ℕ)
    (h : Fintype.card G ≤ r) : MiddleAllocation (middleSets B lo hi) r lo hi :=
  allocateMiddleFamily (middleSets B lo hi) r lo hi (middleSets_card_le B r lo hi h)
    (fun _ hU => (mem_middleSets.mp hU).2)

end BoundedArity.Band
