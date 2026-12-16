module

public import UniversalClique.MultiProbe

/-!
# Restrict a larger native table to an earlier observation

Project the synthetic addresses, ordinary and synthetic row budgets
and rounding alphabet together. This is a pointwise equality on the
same physical draw, including off-support inputs.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset FiniteScore
open scoped Classical

variable {B C P E X Z Y : Type} {k t u l : ℕ}

def liftChoice (h : u ≤ l) : Choice u → Choice l := Option.map (Option.map (Fin.castLE h))

def liftRows (σ : B ↪ C) (h : u ≤ l) (γ : B → Fin (u+1)) : C → Fin (l+1) :=
  Function.extend σ (fun b => Fin.castLE (Nat.succ_le_succ h) (γ b)) (fun _ => 0)

def restrictMark (σ : B ↪ C) (h : u ≤ l) (π : Y → Z)
    (M : MultiMark C l Y) : MultiMark B u Z :=
  fun γ A i j => π (M (liftRows σ h γ) (A.map σ) (liftChoice h i) (liftChoice h j))

private theorem lift_allowed (h : u ≤ l) (a : Bool) (i : Choice u) :
    allowed a (liftChoice h i) = liftChoice h (allowed a i) := by
  rcases i with _|(_|j) <;> cases a <;> rfl

variable (σ : B ↪ C) (ι : C ↪ E) (e : AssignmentKeys P E k) (h : u ≤ l) (hl : l ≤ t)
    (w : KeyDraw k t X) (γ : B → Fin (u+1))

private theorem lift_copy (x : P) (i : Choice u) :
    atCopy (probeDraw ι e hl w (liftRows σ h γ)) (e (.inl x)) (liftChoice h i) =
      atCopy (probeDraw (σ.trans ι) e (h.trans hl) w γ) (e (.inl x)) i := by
  rcases i with _|(_|j)
  · have hn {D : Type} (d : D ↪ E) : ¬∃ b, e (.inr (d b)) = e (.inl x) := by
      rintro ⟨b,hb⟩
      cases e.injective hb
    simp only [liftChoice,Option.map_none,atCopy,probeDraw,Fin.cases_zero,dite_eq_right (hn _)]
  · rfl
  change (probeDraw ι e hl w (liftRows σ h γ)).2 (Fin.castLE h j).succ _ = _
  rw [probeDraw_positive,atCopy,probeDraw_positive]
  rfl

private theorem lift_columns (x y : P) (A : Finset B) (i j : Choice u) :
    columns (subKeys ι e) x y (A.map σ) (liftChoice h i) (liftChoice h j) =
      columns (subKeys (σ.trans ι) e) x y A i j := by
  have hk (a : Fin k) (r : Choice u) : keysAt a (liftChoice h r) = keysAt a r := by
    cases r <;> rfl
  rw [columns,columns,map_map,hk,hk]
  rfl

private theorem lift_observe (x y : P) (A : Finset B) (i j : Choice u) :
    let H := columns (subKeys (σ.trans ι) e) x y A i j
    observe H (copies (probeDraw ι e hl w (liftRows σ h γ)) (subKeys ι e)
      x y (liftChoice h i) (liftChoice h j)) =
      observe H (copies (probeDraw (σ.trans ι) e (h.trans hl) w γ)
        (subKeys (σ.trans ι) e) x y i j) := by
  intro H
  refine (observe_eq _ _ _).mpr ⟨rfl,?_⟩
  intro a ha
  have hx := lift_copy σ ι e h hl w γ x i
  have hy := lift_copy σ ι e h hl w γ y j
  change Function.update (Function.update _ (e (.inl y))
    (atCopy _ (e (.inl y)) (liftChoice h j))) (e (.inl x))
    (atCopy _ (e (.inl x)) (liftChoice h i)) a =
    Function.update (Function.update _ (e (.inl y))
      (atCopy _ (e (.inl y)) j)) (e (.inl x)) (atCopy _ (e (.inl x)) i) a
  rw [hx,hy]
  by_cases hax : a = e (.inl x)
  · rw [hax,Function.update_self,Function.update_self]
  rw [Function.update_of_ne hax,Function.update_of_ne hax]
  by_cases hay : a = e (.inl y)
  · rw [hay,Function.update_self,Function.update_self]
  rw [Function.update_of_ne hay,Function.update_of_ne hay]
  have hk {r : Choice u} {z : Fin k} (hne : a ≠ z) : a ∉ keysAt z r := by
    unfold keysAt
    split <;> simp [hne]
  obtain ⟨b,_,hb⟩ := mem_map.mp ((mem_union.mp ((mem_union.mp ha).resolve_right
    (hk hay))).resolve_right (hk hax))
  change e (.inr (ι (σ b))) = a at hb
  rw [← hb,probeDraw_synthetic ι e hl w _ (σ b),liftRows,σ.injective.extend_apply]
  exact (probeDraw_synthetic (σ.trans ι) e (h.trans hl) w γ b).symm

theorem multiTable_project [Fintype X] (v : FiniteSetup k X)
    (p : X → Fin k → X → ℝ) (r : ℝ → Y) (π : Y → Z) (x y : P) (a b : Bool) :
    restrictMark σ h π (multiTable ι e hl v p r w x y a b) =
      multiTable (σ.trans ι) e (h.trans hl) v p (π ∘ r) w x y a b := by
  funext γ A i j
  have hj : (if x = y then none else allowed b (liftChoice h j)) =
      liftChoice h (if x = y then none else allowed b j) := by
    split
    · rfl
    exact lift_allowed h b j
  simp only [restrictMark,multiTable,FiniteSetup.keyTable,Function.comp_apply,hj,
    lift_allowed h a i,lift_columns,ratio,lift_observe σ ι e h hl w γ]

end UniversalClique.Native
