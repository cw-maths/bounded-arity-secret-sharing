module

public import UniversalClique.TableShort

/-!
# Native marks for a short local panel

Each site supplies its own vertex and one arm on every incident edge.
For two retained zero copies the only additional datum is their common
upper-triangular label. No record of a different site is needed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore
open scoped Classical

variable {n d k u t L R s m D : ℕ} {P E B X Y Z W V : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (S : Finset (Fin m))

private def accessible (s : ℕ) (i : Slots 1 R) (g : Bool) : Prop :=
  SlotPast s i ∨ ∃ x, target f x = i ∧ (g = true → x ∈ S)

section
variable (M : Data W P V) [Inhabited V] [Fintype V]
    {z z' : Sample W P R}
    (K K' : ArrayModel.Kernels m (Vertex s V) (Arm V) (Cell V))
    (hb : prior M hs z = prior M hs z')
    (hv : ∀ x, vertices M hs f z x false = vertices M hs f z' x false)
    (he : ∀ ij, (edges M f z ij).1.1 = (edges M f z' ij).1.1)

variable (hsite : ∀ x ∈ S, (K.draw (vertices M hs f z) (edges M f z)).1 x =
      (K'.draw (vertices M hs f z') (edges M f z')).1 x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x < y → (K.draw (vertices M hs f z) (edges M f z)).2 (x,y) =
      (K'.draw (vertices M hs f z') (edges M f z')).2 (x,y))

include hb hv he hsite hpair in
private theorem private_mark {i j : Slots 1 R} {g h : Bool}
    (hi : accessible f S s i g) (hj : accessible f S s j h) :
    M z.1 (z.2 i) (z.2 j) g h = M z'.1 (z'.2 i) (z'.2 j) g h := by
  have vert (x : Fin m) (a : Bool) (ha : a = true → x ∈ S) :
      vertices M hs f z x a = vertices M hs f z' x a := by
    cases a
    · exact hv x
    exact congrFun (congrArg Prod.fst (hsite x (ha rfl))) true
  have touch (x : Fin m) (a : Bool) (ha : a = true → x ∈ S)
      (b : Slots 1 R) (hb' : SlotPast s b) :
      Agree M z z' (target f x) b a true := by
    obtain ⟨c,rfl⟩ := (mem_range_base hs b).mpr hb'
    exact congrFun (congrArg Prod.snd (vert x a ha)) c
  have forward (x y : Fin m) (hxy : x < y) (a b : Bool)
      (ha : a = true → x ∈ S) (hb' : b = true → y ∈ S) :
      cell M z.1 (z.2 (target f x)) (z.2 (target f y)) a b =
        cell M z'.1 (z'.2 (target f x)) (z'.2 (target f y)) a b := by
    cases a <;> cases b
    · have H := he (x,y)
      simp only [edges,ite_eq_left hxy] at H
      exact H
    · have H := congrFun (congrArg Prod.snd (hsite y (hb' rfl))) x
      simp only [ArrayModel.Kernels.draw,ite_eq_right hxy.not_gt,ite_eq_left hxy,edges] at H
      exact congrArg Prod.snd H
    · have H := congrFun (congrArg Prod.snd (hsite x (ha rfl))) y
      simp only [ArrayModel.Kernels.draw,ite_eq_left hxy,edges] at H
      exact congrArg Prod.snd H
    have H := hpair x (ha rfl) y (hb' rfl) hxy
    simp only [ArrayModel.Kernels.draw,edges,ite_eq_left hxy] at H
    exact H
  rcases hi with hi|⟨x,rfl,hx⟩ <;> rcases hj with hj|⟨y,rfl,hy⟩
  · exact public_mark hs f M hb hv he (.inl hi) (.inl hj)
  · simpa only [block,cell,Bool.and_true,Bool.true_and] using
      congrArg Prod.snd (congrFun (congrFun (touch y h hy i hi) true) g)
  · simpa only [block,cell,Bool.and_true,Bool.true_and] using
      congrArg Prod.fst (congrFun (congrFun (touch x g hx j hj) true) h)
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · exact congrArg Prod.fst (forward x y hxy g h hx hy)
  · have H := congrFun (congrFun (congrArg Prod.fst (vert x g hx)) true) true
    cases g <;> cases h
    · exact congrArg Prod.fst H
    · exact congrArg Prod.fst (congrFun (congrFun (congrArg Prod.fst (vert x true hy)) false) true)
    · exact congrArg Prod.fst (congrFun (congrFun (congrArg Prod.fst (vert x true hx)) true) false)
    exact congrArg Prod.fst H
  exact congrArg Prod.snd (forward y x hxy h g hy hx)

end

variable [Fintype X] [Fintype B] [Fintype Y] [Inhabited Y] (l : ℕ)
    (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) (hu : u ≤ t)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Y) (π : Y → Z)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (a : Fin m ↪ Role n d) (O : Finset (Role n d))

local notation "M" => multiMarks ι hu v p r P
local notation "ann" => multiAnnouncement (P := P) ι hu v p r hs f l

set_option synthInstance.maxSize 4096 in
theorem private_panel (hU : 2 ≤ U.card) (hL : L ≤ u)
    (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (hz : ∀ (q : Selection P E k R) z, restrictSample e q (.inr z) = q.1 (.inr (ι (σ z))))
    (h : ∀ x ∈ U, ∃ i, At k e x i ∧ Available f s i (active O x))
    (model : Announcement m D s (MultiMark B u Y) →
      ArrayModel.Kernels m (Vertex s (MultiMark B u Y)) (Arm (MultiMark B u Y)) (Cell (MultiMark B u Y)))
    {w w' : Experiment k t R X P E × X}
    (he : ann w = ann w')
    (hsite : ∀ i ∈ S, ((model (ann w)).draw (vertices M hs f w.1) (edges M f w.1)).1 i =
      ((model (ann w')).draw (vertices M hs f w'.1) (edges M f w'.1)).1 i)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ((model (ann w)).draw (vertices M hs f w.1) (edges M f w.1)).2 (i,j) =
      ((model (ann w')).draw (vertices M hs f w'.1) (edges M f w'.1)).2 (i,j)) :
    panel (t := t) e b (v.mixMark p b U (π ∘ r)) (S.map a) L w =
      panel (t := t) e b (v.mixMark p b U (π ∘ r)) (S.map a) L w' := by
  have locate (x : Fin n) (hx : x ∈ U) :
      ∃ i, At k e x i ∧ accessible f S s i (active (S.map a) x) := by
    by_cases hx' : active (S.map a) x = true
    · obtain ⟨i,hi,hi'⟩ := mem_map.mp (of_decide_eq_true hx' : Sum.inl x ∈ S.map a)
      refine ⟨target f i,?_,.inr ⟨i,rfl,fun _ => hi⟩⟩
      intro q
      rw [← hi']
      exact congrArg (fun j : Fin m ↪ Fin k => j i) (ha q)
    obtain ⟨i,hi,hi'⟩ := h x hx
    refine ⟨i,hi,?_⟩
    rcases hi' with hp|⟨_,j,hj⟩
    · exact .inl hp
    exact .inr ⟨j,hj,fun ht => (hx' ht).elim⟩
  have hT : S.map a ⊆ FiniteScore.native d U := by
    rw [← hfull]
    exact (map_subset_map.mpr (subset_univ _)).trans subset_union_left
  obtain ⟨hb,hv,he'⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj he)
  apply recover σ ι hu v p r π e b U (S.map a) hU hL hT hz
  intro x hx y hy _
  obtain ⟨i,hi,hi'⟩ := locate x hx
  obtain ⟨j,hj,hj'⟩ := locate y hy
  exact ⟨i,j,hi,hj,private_mark hs f S M (model (ann w)) (model (ann w'))
    (history_back M hs f l w.1 w'.1 hb) (congrFun hv) (congrFun he') hsite hpair hi' hj'⟩

end UniversalClique.Native.Table
