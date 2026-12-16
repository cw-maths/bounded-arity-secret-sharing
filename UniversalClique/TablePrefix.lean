module

public import UniversalClique.TableRecover

/-!
# The public array recovers short panels on its initial prefix

All edges inside the initial prefix are present. For two live targets
the public mark appears in the upper triangle, in both orientations.
No edge between later past rows is used here.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore
open scoped Classical

variable {n d k u t L R s m D : ℕ} {P E B X Y Z S W : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)

def Available (s : ℕ) (i : Slots 1 R) (g : Bool) : Prop :=
  SlotPast s i ∨ (g = false ∧ ∃ x, target f x = i)

section
variable (M : Data W P S) [Inhabited S]
    {z z' : Sample W P R}
    (hb : prior M hs z = prior M hs z')
    (hv : ∀ x, vertices M hs f z x false = vertices M hs f z' x false)
    (he : ∀ ij, (edges M f z ij).1.1 = (edges M f z' ij).1.1)

include hv he in
private theorem live_cell (x y : Fin m) :
    cell M z.1 (z.2 (target f x)) (z.2 (target f y)) false false =
      cell M z'.1 (z'.2 (target f x)) (z'.2 (target f y)) false false := by
  have forward (a b : Fin m) (hab : a < b) :
      cell M z.1 (z.2 (target f a)) (z.2 (target f b)) false false =
        cell M z'.1 (z'.2 (target f a)) (z'.2 (target f b)) false false := by
    have h := he (a,b)
    simp only [edges,ite_eq_left hab] at h
    exact h
  rcases lt_trichotomy x y with h|rfl|h
  · exact forward _ _ h
  · exact congrFun (congrFun (congrArg Prod.fst (hv x)) false) false
  exact congrArg Prod.swap (forward _ _ h)

include hb hv he in
theorem public_mark {i j : Slots 1 R} {g h : Bool}
    (hi : Available f s i g) (hj : Available f s j h) :
    M z.1 (z.2 i) (z.2 j) g h = M z'.1 (z'.2 i) (z'.2 j) g h := by
  have touch (x : Fin m) (a : Slots 1 R) (ha : SlotPast s a) :
      Agree M z z' (target f x) a false true := by
    obtain ⟨b,rfl⟩ := (mem_range_base hs a).mpr ha
    exact congrFun (congrArg Prod.snd (hv x)) b
  rcases hi with hi|⟨rfl,x,rfl⟩ <;> rcases hj with hj|⟨rfl,y,rfl⟩
  · obtain ⟨a,rfl⟩ := (mem_range_base hs _).mpr hi
    obtain ⟨b,rfl⟩ := (mem_range_base hs _).mpr hj
    have h' : Agree M z z' (base hs a) (base hs b) true true := congrFun (congrFun hb a) b
    simpa only [block,cell,Bool.and_true] using congrArg Prod.fst (congrFun (congrFun h' g) h)
  · simpa only [block,cell,Bool.and_true,Bool.false_and] using congrArg Prod.snd (congrFun (congrFun (touch y i hi) false) g)
  · simpa only [block,cell,Bool.and_true,Bool.false_and] using congrArg Prod.fst (congrFun (congrFun (touch x j hj) false) h)
  exact congrArg Prod.fst (live_cell hs f M hv he x y)

end

variable [Fintype X] [Inhabited Y] (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) (hu : u ≤ t)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Y) (π : Y → Z)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (O : Finset (Role n d))

theorem prefix_reads (hU : 2 ≤ U.card) (hL : L ≤ u) (hO : O ⊆ FiniteScore.native d U)
    (hz : ∀ (q : Selection P E k R) z, restrictSample e q (.inr z) = q.1 (.inr (ι (σ z))))
    (h : ∀ x ∈ U, ∃ i, At k e x i ∧ Available f s i (active O x)) :
    Reads (multiAnnouncement (P := P) ι hu v p r hs f l)
      (panel (t := t) e b (v.mixMark p b U (π ∘ r)) O L) := by
  intro w w' he
  obtain ⟨hb,hv,he'⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj he)
  let M := multiMarks ι hu v p r P
  apply recover σ ι hu v p r π e b U O hU hL hO hz
  intro x hx y hy _
  obtain ⟨i,hi,hi'⟩ := h x hx
  obtain ⟨j,hj,hj'⟩ := h y hy
  exact ⟨i,j,hi,hj,public_mark hs f M (history_back M hs f l w.1 w'.1 hb)
    (congrFun hv) (congrFun he') hi' hj'⟩

end UniversalClique.Native.Table
