module

public import UniversalClique.NativeData
public import UniversalClique.NativeTransport
public import Mathlib.Logic.Equiv.Fintype

/-!
# Native observations across the two lists

Both endpoints may have their own status. The false tag at a live
endpoint reads only the selected projection. A true tag reads the full
block, including all projections, as needed for full endpoint records.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset Grid
open scoped Classical

abbrev Mode := Bool × Bool
abbrev Sample (W P : Type) (R : ℕ) := W × Assignment 1 R P
abbrev Panel (S : Type) := Option (Block S) × Option (Block S) × Finset (Block S)

variable {W P S : Type} {R : ℕ} (m : Data W P S)

def cross (s : Mode) (w : W) (A B : Finset (P × Bool)) : Finset (Block S) :=
  (A ×ˢ B).image fun t => block m w t.1.1 t.2.1 (t.1.2 || s.1) (t.2.2 || s.2)

theorem cross_single (s : Mode) (w : W) (x y : P) (a b : Bool) :
    cross m s w {(x,a)} {(y,b)} = {block m w x y (a || s.1) (b || s.2)} := by
  simp [cross]

def output [Inhabited S] (v : Panel S) : Block S :=
  if h : v.2.2.Nonempty then h.choose else default

theorem output_single [Inhabited S] (u v : Option (Block S)) (r : Block S) :
    output (u,v,{r}) = r := by
  have h : ({r} : Finset (Block S)).Nonempty := singleton_nonempty r
  unfold output
  rw [dite_eq_left h]
  exact mem_singleton.mp h.choose_spec

def Agree (z z' : Sample W P R) (i j : Slots 1 R) (a b : Bool) : Prop :=
  block m z.1 (z.2 i) (z.2 j) a b = block m z'.1 (z'.2 i) (z'.2 j) a b

variable {m} {z z' : Sample W P R} {i j : Slots 1 R} {a b : Bool}

theorem Agree.flip (h : Agree m z z' i j a b) : Agree m z z' j i b a := by
  funext u v
  exact congrArg Prod.swap (congrFun (congrFun h v) u)

theorem Agree.weaken (h : Agree m z z' i j a b) (c e : Bool) (ha : c = false ∨ a = true)
    (hb : e = false ∨ b = true) : Agree m z z' i j c e := by
  funext u v
  have h' := congrFun (congrFun h (u && c)) (v && e)
  have he : ((u && c) && a) = (u && c) := by rcases ha with rfl|rfl <;> simp
  have hf : ((v && e) && b) = (v && e) := by rcases hb with rfl|rfl <;> simp
  simpa only [block,he,hf] using h'

theorem Agree.full (h : Agree m z z' i j true true) (c e : Bool) :
    Agree m z z' i j c e := h.weaken c e (.inr rfl) (.inr rfl)

end UniversalClique.Native
