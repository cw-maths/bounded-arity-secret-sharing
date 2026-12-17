module

public import UniversalClique.DecoderTransport

/-!
# Private tables for input-dependent draws

A table has one independent output per possible input. To encode an
already sampled answer, overwrite its entry in a fresh table. This
operation is defined even for answers of zero mass. When the answer
has the prescribed law, the entire table retains its product law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.PrivateTable

open Finset hiding attach
open Selective RelativeEntropy FiniteScore ArmRepair
open scoped Classical

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def write (p : X → Y → ℝ) (x : X) (y : Y) :=
  marginal (independent p) (fun t => Function.update t x y)

theorem write_law (p : X → Y → ℝ) (hp : ∀ x, Law (p x)) (x : X) (y : Y) :
    Law (write p x y) :=
  ⟨marginal_nonneg (independent_law p hp).nn _,(total _ _).trans (independent_law p hp).norm⟩

theorem read_write (p : X → Y → ℝ) (x : X) (y : Y) (t : X → Y)
    (h : write p x y t ≠ 0) : t x = y := by
  by_contra hn
  apply h
  refine sum_eq_zero fun u _ => ?_
  have ne : Function.update u x y ≠ t := by
    intro e
    exact hn (by rw [← e, Function.update_self])
  exact ite_eq_right ne

theorem write_preserves (p : X → Y → ℝ) (hp : ∀ x, Law (p x)) (x : X) :
    push (write p x) (p x) = independent p := by
  funext t
  have hr := ArrayModel.resample p (fun i => (hp i).norm) x
    (fun u => if u = t then (1 : ℝ) else 0)
  rw [push]
  simp only [write,marginal,independent,mul_sum,mul_ite,mul_one,mul_zero] at hr ⊢
  rw [sum_comm]
  simpa only [sum_ite_eq',mem_univ,ite_true,mul_comm] using hr.symm

def fill (p : I → X → Y → ℝ) (x : I → X) (y : I → Y) :=
  independent fun i => write (p i) (x i) (y i)

theorem fill_preserves [DecidableEq I] (p : I → X → Y → ℝ) (hp : ∀ i x, Law (p i x)) (x : I → X) :
    push (fill p x) (independent fun i => p i (x i)) =
      independent (fun i => independent (p i)) := by
  funext t
  change _ = ∏ i, independent (p i) (t i)
  simp_rw [← show ∀ i, push (write (p i) (x i)) (p i (x i)) = independent (p i) from
    fun i => write_preserves _ (hp i) (x i)]
  unfold push
  rw [Fintype.prod_sum (κ := fun _ : I => Y)
    (fun i y => p i (x i) y * write (p i) (x i) y (t i))]
  exact sum_congr rfl fun y _ => (prod_mul_distrib).symm

variable {J : Type} [Fintype J] (active : J → Prop) [DecidablePred active]

/-- Inactive label slots are never used. Give them a fixed table. -/
def padded [Inhabited Y] (p : Subtype active → X → Y → ℝ) (j : J) (t : X → Y) :=
  if h : active j then independent (p ⟨j,h⟩) t else if t = default then (1 : ℝ) else 0

def fillSome [Inhabited Y] (p : Subtype active → X → Y → ℝ)
    (x : Subtype active → X) (y : Subtype active → Y) :=
  independent fun j t => if h : active j then
    write (p ⟨j,h⟩) (x ⟨j,h⟩) (y ⟨j,h⟩) t else if t = default then (1 : ℝ) else 0

omit [Fintype J] in
theorem padded_law [Inhabited Y] (p : Subtype active → X → Y → ℝ)
    (hp : ∀ i x, Law (p i x)) (j : J) : Law (padded active p j) := by
  by_cases h : active j
  · unfold padded; simpa only [dite_eq_left h] using independent_law _ (hp ⟨j,h⟩)
  constructor
  · intro t
    simp only [padded,dite_eq_right h]
    split <;> norm_num
  simp [padded,h]

theorem fillSome_law [Inhabited Y] (p : Subtype active → X → Y → ℝ)
    (hp : ∀ i x, Law (p i x)) (x : Subtype active → X) (y : Subtype active → Y) :
    Law (fillSome active p x y) := by
  apply independent_law
  intro j
  by_cases h : active j
  · simpa only [dite_eq_left h] using write_law _ (hp ⟨j,h⟩) (x ⟨j,h⟩) (y ⟨j,h⟩)
  have H := padded_law active p hp j
  unfold padded at H
  simpa only [dite_eq_right h] using H

theorem fillSome_preserves [Inhabited Y] (p : Subtype active → X → Y → ℝ)
    (hp : ∀ i x, Law (p i x)) (x : Subtype active → X) :
    push (fillSome active p x) (independent fun i => p i (x i)) =
      independent (padded active p) := by
  funext t
  have H := congrFun (fill_preserves p hp x) (fun i => t i.val)
  unfold push fillSome padded independent at *
  simp only [← Fintype.prod_subtype_mul_prod_subtype active, dite_eq_left (Subtype.property _),
    show ∀ i : {j // ¬active j}, ¬active i.val from fun i => i.property, dite_false]
  simp only [fill,independent] at H
  simp only [← mul_assoc,← sum_mul]
  exact congrArg (· * (∏ j : {j // ¬active j}, if t j.val = default then (1 : ℝ) else 0)) H


variable {H B : Type} [Fintype H] [Fintype B] [Inhabited B]
    (p : I → X → Y → ℝ) (q : Subtype active → H → B → ℝ)
    (x : I → X) (a : (I → Y) → Subtype active → H)

/-- The second table addresses can depend on all first-stage answers. -/
def encode (z : (Subtype active → B) × (I → Y)) (t : (J → H → B) × (I → X → Y)) :=
  fill p x z.2 t.2 * fillSome active q (a z.2) z.1 t.1

theorem encode_law (hp : ∀ i u, Law (p i u)) (hq : ∀ j v, Law (q j v))
    (z : (Subtype active → B) × (I → Y)) : Law (encode active p q x a z) := by
  have hs : Law (fill p x z.2) := independent_law _ fun i => write_law _ (hp i) _ _
  have ht := fillSome_law active q hq (a z.2) z.1
  refine ⟨fun t => mul_nonneg (hs.nn _) (ht.nn _),?_⟩
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [encode,← mul_sum,ht.norm,mul_one,hs.norm]

theorem encode_reference [DecidableEq I] (hp : ∀ i u, Law (p i u)) (hq : ∀ j v, Law (q j v)) :
    push (encode active p q x a)
        (stages (fun i => p i (x i)) (fun y j => q j (a y j))) =
      fun t => independent (fun i => independent (p i)) t.2 *
        independent (padded active q) t.1 := by
  funext t
  rw [push,Fintype.sum_prod_type,sum_comm,← fill_preserves p hp x,push,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← fillSome_preserves active q hq (a y),push,mul_sum]
  exact sum_congr rfl fun z _ => by unfold stages attach encode; ring

theorem decode (z : (Subtype active → B) × (I → Y))
    (t : (J → H → B) × (I → X → Y)) (ht : encode active p q x a z t ≠ 0) :
    let y := fun i => t.2 i (x i)
    ((fun j : Subtype active => t.1 j.val (a y j)),y) = z := by
  intro y
  have hy : y = z.2 := by
    funext i
    apply read_write (p i)
    intro h
    exact ht (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) h) _)
  rw [hy]
  refine Prod.ext ?_ rfl
  funext j
  apply read_write (q j)
  intro h
  apply ht
  apply mul_eq_zero_of_right
  unfold fillSome independent
  exact prod_eq_zero (mem_univ j.val) (by simp only [dite_eq_left j.property]; exact h)

end UniversalClique.PrivateTable
