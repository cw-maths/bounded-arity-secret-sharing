module

public import UniversalClique.ArraySide
public import UniversalClique.ArrayVertices

/-!
# Each side reads only its own vertex and shared arm

Overwriting a fresh edge changes one coordinate of the increment.
The larger block obtained by inserting the site already determines
the original increment and history. Its test expectation depends on
vertices inside that block. A supported history fixes all of them
except the inserted vertex.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (S : Finset (Fin m))

/-- A fresh edge can be overwritten after forming the increment. -/
theorem update_increment (i k : Fin m) (hk : k ∉ S) (hne : i ≠ k)
    (v : Fin m → V) (y : Fin m × Fin m → A × A × L) (e : A × A × L) :
    (records m V A L).inc S i (b.draw v (Function.update y (min i k,max i k) e)) =
      let x := (records m V A L).inc S i (b.draw v y)
      ((x.1.1, Function.update x.1.2 k (if i < k then e.1 else e.2.1)), x.2) := by
  apply Prod.ext
  · refine Prod.ext rfl ?_
    funext j
    by_cases hj : j = k
    · subst j
      rcases lt_or_gt_of_ne hne with h|h
      · simp [records,draw,h,min_eq_left h.le,max_eq_right h.le]
      · simp [records,draw,h,h.not_gt,min_eq_right h.le,max_eq_left h.le]
    rcases lt_or_gt_of_ne hne with h|h
    · simp [records,draw,min_eq_left h.le,max_eq_right h.le,hne,hj]
    · simp [records,draw,min_eq_right h.le,max_eq_left h.le,hne,hj]
  · funext j
    by_cases hs : j ∈ S
    · have hj : j ≠ k := fun eq => hk (eq ▸ hs)
      have hu : (min i j,max i j) ≠ (min i k,max i k) := by
        rcases le_total i j with h|h <;> rcases le_total i k with g|g
        · simp [min_eq_left h,max_eq_right h,min_eq_left g,max_eq_right g,hj]
        · simp [min_eq_left h,max_eq_right h,min_eq_right g,max_eq_left g,hne]
        · simp [min_eq_right h,max_eq_left h,min_eq_left g,max_eq_right g,hne]
        · simp [min_eq_right h,max_eq_left h,min_eq_right g,max_eq_left g,hj]
      simp [records,label,draw,hu]
    · simp [records,hs]

private theorem increment_test (i : Fin m) (hi : i ∉ S) (a : History m V A L)
    (f : Increment m V A L → ℝ) (v w : Fin m → V) (hv : ∀ j ∈ insert i S, v j = w j) :
    b.atHistory S v a (fun y => f ((records m V A L).inc S i (b.draw v y))) =
      b.atHistory S w a (fun y => f ((records m V A L).inc S i (b.draw w y))) := by
  let t (z : Outcome m V A L) :=
    if (records m V A L).hist S z = a then f ((records m V A L).inc S i z) else 0
  have ht : t.FactorsThrough ((records m V A L).hist (insert i S)) := by
    intro z u h
    obtain ⟨hh,hx⟩ := (single S i hi z u).mp h
    unfold t
    rw [hh,hx]
  obtain ⟨H,hH,he⟩ := b.history_test (insert i S)
    (Function.extend ((records m V A L).hist (insert i S)) t (fun _ => 0))
  have heq (u : Fin m → V) :
      b.atHistory S u a (fun y => f ((records m V A L).inc S i (b.draw u y))) = H u := by
    rw [← he]
    simp only [ht.extend_apply]
    rfl
  rw [heq,heq,hH v w hv]

theorem side_congr (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (a : History m V A L) (f : Increment m V A L → ℝ) (v w : Fin m → V) (e d : A × A × L)
    (hv : ∀ j ∈ insert i S, v j = w j)
    (he : (if i < k then e.1 else e.2.1) = (if i < k then d.1 else d.2.1)) :
    b.side S i k v a e f = b.side S i k w a d f := by
  unfold side
  simp only [b.update_increment S i k hk hne, he]
  exact congrArg₂ (· / ·) (b.increment_test S i hi a
    (fun x => f ((x.1.1, Function.update x.1.2 k (if i < k then d.1 else d.2.1)), x.2)) v w hv)
    (b.increment_test S i hi a (fun _ => 1) v w hv)

theorem agree_history (a : History m V A L) (v w : Fin m → V)
    (hv : b.atHistory S v a (fun _ => 1) ≠ 0) (hw : b.atHistory S w a (fun _ => 1) ≠ 0) :
    ∀ j ∈ S, v j = w j := by
  have ex (u : Fin m → V) (hu : b.atHistory S u a (fun _ => 1) ≠ 0) :
      ∃ y, (records m V A L).hist S (b.draw u y) = a := by
    by_contra! h
    exact hu (by simp [atHistory,h])
  obtain ⟨y,hy⟩ := ex v hv
  obtain ⟨z,hz⟩ := ex w hw
  intro j hj
  exact congrArg Prod.fst (((hist_eq S _ _).mp (hy.trans hz.symm)).1 j hj)

/-- At supported assignments, each side has a single conditional
expectation as a function of its own vertex and its own arm. -/
theorem side_locality (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (a : History m V A L) (f : Increment m V A L → ℝ) :
    ∃ M : V × A → ℝ, ∀ v, b.atHistory S v a (fun _ => 1) ≠ 0 →
      ∀ e, b.side S i k v a e f = M (v i, if i < k then e.1 else e.2.1) := by
  let X := {v // b.atHistory S v a (fun _ => 1) ≠ 0} × A × A × L
  let π (x : X) := (x.1.val i, if i < k then x.2.1 else x.2.2.1)
  let t (x : X) := b.side S i k x.1.val a x.2 f
  have ht : t.FactorsThrough π := by
    rintro ⟨⟨v,hv⟩,e⟩ ⟨⟨w,hw⟩,d⟩ h
    refine b.side_congr S i k hi hk hne a f v w e d ?_ (congrArg Prod.snd h)
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact congrArg Prod.fst h
    · exact b.agree_history S a v w hv hw j hj
  exact ⟨Function.extend π t (fun _ => 0), fun v hv e =>
    (ht.extend_apply (fun _ => 0) (⟨v,hv⟩,e)).symm⟩

end UniversalClique.ArrayModel.Kernels
