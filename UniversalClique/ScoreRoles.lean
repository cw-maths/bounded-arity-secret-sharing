module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

/-!
# Swapping ordinary roles with a fresh layer of synthetic roles

At depth d, a visible score can use any synthetic roles in earlier
layers and at most two ordinary roles of the selected set. Retain those
ordinary roles and exchange all other ordinary roles with layer d.
A packed score with at most two retained roles then becomes visible at
the next depth. Every earlier visible score on the retained set is fixed.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open Finset

abbrev Role (n D : ℕ) := Fin n ⊕ (Fin D × Fin n)

variable {n D : ℕ} {U B : Finset (Fin n)} {S : Finset (Role n D)}

def native (D : ℕ) (U : Finset (Fin n)) : Finset (Role n D) :=
  U.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def ordinary (S : Finset (Role n D)) : Finset (Fin n) :=
  univ.filter fun i => Sum.inl i ∈ S

@[simp] theorem mem_ordinary (i : Fin n) : i ∈ ordinary S ↔ Sum.inl i ∈ S := by
  simp [ordinary]

@[simp] theorem ordinary_native (D : ℕ) (U : Finset (Fin n)) :
    ordinary (native D U) = U := by
  ext i
  rw [mem_ordinary, native, mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (show a = i from Sum.inl.inj he) ▸ ha
  · exact fun h => ⟨i,h,rfl⟩

def Visible (U : Finset (Fin n)) (d : ℕ) (S : Finset (Role n D)) : Prop :=
  ordinary S ⊆ U ∧ (ordinary S).card ≤ 2 ∧
    ∀ r i, Sum.inr (r,i) ∈ S → r.val < d

theorem visible_mono {d : ℕ} (h : Visible U d S) : Visible U (d + 1) S :=
  ⟨h.1,h.2.1,fun r i hi => Nat.lt_succ_of_lt (h.2.2 r i hi)⟩

theorem visible_native (D d : ℕ) (U : Finset (Fin n)) (h : U.card ≤ 2) :
    Visible U d (native D U) := by
  rw [Visible, ordinary_native]
  exact ⟨Subset.rfl,h,by simp [native]⟩

def move (U : Finset (Fin n)) (d : Fin D) : Role n D → Role n D
  | Sum.inl i => if i ∈ U then Sum.inl i else Sum.inr (d,i)
  | Sum.inr (r,i) => if r = d ∧ i ∉ U then Sum.inl i else Sum.inr (r,i)

theorem move_twice (U : Finset (Fin n)) (d : Fin D) :
    Function.Involutive (move U d) := by
  rintro (i|⟨r,i⟩)
  · by_cases h : i ∈ U <;> simp [move,h]
  · by_cases h : r = d ∧ i ∉ U
    · obtain ⟨rfl,hi⟩ := h
      simp [move,hi]
    · simp [move,h]

def exchange (U : Finset (Fin n)) (d : Fin D) : Equiv.Perm (Role n D) :=
  ⟨move U d, move U d, move_twice U d, move_twice U d⟩

theorem exchange_twice (U : Finset (Fin n)) (d : Fin D) :
    Function.Involutive (exchange U d) := move_twice U d

theorem exchange_ordinary (U : Finset (Fin n)) (d : Fin D) (i : Fin n) :
    exchange U d (Sum.inl i) = if i ∈ U then Sum.inl i else Sum.inr (d,i) := rfl

theorem exchange_synthetic (U : Finset (Fin n)) (d r : Fin D) (i : Fin n) :
    exchange U d (Sum.inr (r,i)) =
      if r = d ∧ i ∉ U then Sum.inl i else Sum.inr (r,i) := rfl

private theorem fixed (e : Equiv.Perm (Role n D)) (h : ∀ x ∈ S, e x = x) :
    S.map e.toEmbedding = S := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h y hy).symm ▸ hy
  · exact fun hx => ⟨x,hx,h x hx⟩

theorem fix_native (U : Finset (Fin n)) (d : Fin D) :
    (native D U).map (exchange U d).toEmbedding = native D U := by
  apply fixed
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact (exchange_ordinary U d i).trans (ite_eq_left hi)

theorem fix_visible (d : Fin D) (h : Visible U d.val S) :
    S.map (exchange U d).toEmbedding = S := by
  apply fixed
  rintro (i|⟨r,i⟩) hi
  · exact (exchange_ordinary U d i).trans (ite_eq_left (h.1 ((mem_ordinary i).mpr hi)))
  · have hr : r ≠ d := (Fin.lt_def.mpr (h.2.2 r i hi)).ne
    simp [exchange_synthetic,hr]

private theorem expose (d : Fin D) (h : (U ∩ ordinary S).card ≤ 2)
    (hs : ∀ r i, Sum.inr (r,i) ∈ S → r.val < d.val) :
    Visible U (d.val + 1) (S.map (exchange U d).toEmbedding) := by
  have hsub : ordinary (S.map (exchange U d).toEmbedding) ⊆ U ∩ ordinary S := by
    intro i hi
    obtain ⟨x,hx,hx'⟩ := mem_map.mp ((mem_ordinary i).mp hi)
    have he : exchange U d (Sum.inl i) ∈ S := by
      change exchange U d x = Sum.inl i at hx'
      rwa [← hx', exchange_twice]
    by_cases hU : i ∈ U
    · rw [exchange_ordinary, ite_eq_left hU] at he
      exact mem_inter.mpr ⟨hU,(mem_ordinary i).mpr he⟩
    rw [exchange_ordinary, ite_eq_right hU] at he
    exact (lt_irrefl _ (hs d i he)).elim
  refine ⟨fun i hi => (mem_inter.mp (hsub hi)).1, (card_le_card hsub).trans h, ?_⟩
  intro r i hi
  obtain ⟨x,hx,hx'⟩ := mem_map.mp hi
  have he : exchange U d (Sum.inr (r,i)) ∈ S := by
    change exchange U d x = Sum.inr (r,i) at hx'
    rwa [← hx', exchange_twice]
  by_cases hr : r = d
  · subst r
    exact Nat.lt_succ_self _
  simp only [exchange_synthetic, hr, false_and, ite_false] at he
  exact Nat.lt_succ_of_lt (hs r i he)

theorem expose_native (d : Fin D) (h : (U ∩ B).card ≤ 2) :
    Visible U (d.val + 1) ((native D B).map (exchange U d).toEmbedding) := by
  refine expose d (by simpa using h) ?_
  simp [native]

theorem expose_visible (U : Finset (Fin n)) (d : Fin D) (h : Visible B d.val S) :
    Visible U (d.val + 1) (S.map (exchange U d).toEmbedding) :=
  expose d ((card_le_card inter_subset_right).trans h.2.1) h.2.2

end UniversalClique.FiniteScore
