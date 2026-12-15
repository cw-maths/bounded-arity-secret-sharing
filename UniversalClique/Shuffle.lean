module

public import UniversalClique.Sample
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# The permutation coupling for all helper addresses

At a fixed stage the center omits the two labels that are about to be
changed. Translating each omitted label by an amount determined by this
center is a permutation, hence preserves the uniform law. We use the
residue of the clipped center to define this translation even on bad
samples. The center is unclipped on good samples. Nesting is unconditional.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset

variable {k : ℕ}

noncomputable def target (j : Offset k) (T : Finset (Row k)) (b : Bool) : Label k :=
  if b then ((canonicalCodec k).symm (j, T)).2 else ((canonicalCodec k).symm (j, T)).1

theorem center_congr (i : Stage k) {w w' : Sample k} (b : Bool)
    (h : ∀ r, r ≠ i → w (b, r) = w' (b, r)) :
    center i w b = center i w' b := by
  funext z
  unfold center
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [h r (mem_erase.mp hr).1]

noncomputable def translate (i : Stage k) (j : Offset k)
    (T : Finset (Row k)) (w : Sample k) : Sample k := fun x =>
  if x.2 = i then w x + (target j T x.1 - residue (fill (center i w x.1))) else w x

theorem translate_injective (i : Stage k) (j : Offset k) (T : Finset (Row k)) :
    Function.Injective (translate i j T) := by
  intro w w' h
  have hoff (b : Bool) (r : Stage k) (hr : r ≠ i) : w (b, r) = w' (b, r) := by
    simpa only [translate, ite_eq_right hr] using congrFun h (b, r)
  funext ⟨b, r⟩
  by_cases hr : r = i
  · subst r
    have hi := congrFun h (b, i)
    simp only [translate, ↓reduceIte, center_congr i b (hoff b)] at hi
    exact add_right_cancel hi
  · exact hoff b r hr

/-- The same permutation acts on the entire sample. Its definition is
independent of the guard offsets and of the role order. -/
noncomputable def shuffle (i : Stage k) (j : Offset k) (T : Finset (Row k)) :
    Equiv.Perm (Sample k) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (translate_injective i j T))

theorem shuffle_off (i : Stage k) (j : Offset k) (T : Finset (Row k)) (w : Sample k)
    (b : Bool) (r : Stage k) (hr : r ≠ i) :
    shuffle i j T w (b, r) = w (b, r) := by
  simp only [shuffle, Equiv.ofBijective_apply, translate, ite_eq_right hr]

theorem center_shuffle (i : Stage k) (j : Offset k) (T : Finset (Row k)) (w : Sample k)
    (b : Bool) : center i (shuffle i j T w) b = center i w b :=
  center_congr i b (shuffle_off i j T w b)

theorem shuffle_target (i : Stage k) (j : Offset k) (T : Finset (Row k)) (w : Sample k)
    (b : Bool) :
    residue (fill (center i w b)) - w (b, i) + shuffle i j T w (b, i) = target j T b := by
  let _ : NeZero (modulus k) := ⟨(modulus_pos k).ne'⟩
  simp only [shuffle, Equiv.ofBijective_apply, translate, ↓reduceIte]
  rw [← add_assoc, sub_add_cancel, add_comm, sub_add_cancel]

theorem level_lower (i : Stage k) (w : Sample k) (b : Bool) (z : Label k) :
    level i.val w b z = center i w b z - (if w (b,i) = z then 1 else 0) := by
  unfold level center
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [lt_self_iff_false, ite_false]
  split <;> omega

theorem level_succ (i : Stage k) (w : Sample k) (b : Bool) (z : Label k) :
    level (i.val+1) w b z = center i w b z + (if w (b,i) = z then 1 else 0) := by
  unfold level center
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [Nat.lt_succ_self, ite_true]
  rw [add_comm (if w (b,i) = z then (1 : ℤ) else 0), ← add_assoc]
  congr 2
  apply sum_congr rfl
  intro r hr
  have hne : r.val ≠ i.val := fun he => (mem_erase.mp hr).1 (Fin.ext he)
  simp only [show r.val < i.val+1 ↔ r.val < i.val by omega]

theorem level_upper (i : Stage k) (j : Offset k) (T : Finset (Row k)) (w : Sample k)
    (b : Bool) (z : Label k) :
    level (i.val+1) (shuffle i j T w) b z =
      center i w b z + (if shuffle i j T w (b,i) = z then 1 else 0) := by
  rw [level_succ, center_shuffle]

theorem shuffle_contains (i : Stage k) (j : Offset k) (T : Finset (Row k)) (w : Sample k) :
    endpoint i.val w ⊆ endpoint (i.val+1) (shuffle i j T w) := by
  apply banks_mono
  intro b
  apply fill_mono
  intro z
  rw [level_lower, level_upper]
  split_ifs <;> omega

end UniversalClique.Walk
