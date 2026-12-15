module

public import UniversalClique.GridVisible
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

/-!
# Embedding a grid into fresh layers

Keep the chosen live index and place every other grid position in a
block strictly beyond the old layers. A grid permutation can then
be extended by fixing all unused positions.
-/

@[expose] public section

namespace UniversalClique.Grid

variable {n D d R : ℕ}

theorem chunk (i : Fin n) (h : d + (D+1)*n ≤ R) :
    ∃ f : Index n D ↪ Index 1 R, f (live D i) = live R 0 ∧
      ∀ x, x ≠ live D i → (¬ Past d (f x)) ∧ Past (d + (D+1)*n) (f x) := by
  let e : Index n D ≃ Fin ((D+1)*n) := Fintype.equivFinOfCardEq (by simp [Index])
  let r (x : Index n D) : Fin R :=
    ⟨d + (e x).val,lt_of_lt_of_le (Nat.add_lt_add_left (e x).isLt d) h⟩
  have hr : Function.Injective r := by
    intro x y hxy
    exact e.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hxy)))
  let f (x : Index n D) : Index 1 R := if x = live D i then live R 0 else (some (r x),0)
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = live D i <;> by_cases hy : y = live D i
    · exact hx.trans hy.symm
    · simp only [f,ite_eq_left hx,ite_eq_right hy] at hxy
      simp [live] at hxy
    · simp only [f,ite_eq_right hx,ite_eq_left hy] at hxy
      simp [live] at hxy
    · exact hr (by simpa [f,hx,hy] using hxy)
  refine ⟨⟨f,hf⟩,ite_eq_left rfl,?_⟩
  intro x hx
  change ¬ Past d (f x) ∧ Past (d + (D+1)*n) (f x)
  rw [show f x = (some (r x),0) from ite_eq_right hx]
  refine ⟨?_,r x,rfl,Nat.add_lt_add_left (e x).isLt d⟩
  rintro ⟨s,hs,hs'⟩
  rw [← Option.some.inj hs] at hs'
  exact (Nat.not_lt_of_le (Nat.le_add_right d (e x).val)) hs'

theorem extend_perm (f : Index n D ↪ Index 1 R) (π : Equiv.Perm (Index n D)) :
    ∃ ρ : Equiv.Perm (Index 1 R), (∀ x, ρ (f x) = f (π x)) ∧
      ∀ x, x ∉ Set.range f → ρ x = x := by
  classical
  let e := Equiv.ofInjective f f.injective
  exact ⟨π.extendDomain e,π.extendDomain_apply_image e,
    fun _ h => π.extendDomain_apply_not_subtype e h⟩

end UniversalClique.Grid
