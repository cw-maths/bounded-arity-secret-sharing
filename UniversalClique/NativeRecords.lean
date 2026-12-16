module

public import UniversalClique.NativePanel

/-!
# Recovering native data from full records

The two full records retain every unary observation and every block
other than the distinguished pair inside the extended prefix. Both
endpoint statuses are available on a true tag, independently of the
mode selected for the predictor.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset

variable {W P S : Type} {R t : ℕ} {m : Data W P S} {s : Mode} {z z' : Sample W P R}

private theorem one_tag (f : Index 1 R ↪ P) (x : Index 1 R) :
    physical f {(x,true)} = {(f x,true)} := by
  rw [physical,map_singleton]
  rfl

private theorem two_tags [DecidableEq P] (f : Index 1 R ↪ P) (x y : Index 1 R) :
    physical f {(x,true),(y,false),(y,true)} = {(f x,true),(f y,false),(f y,true)} := by
  rw [physical,map_insert,map_insert,map_singleton]
  rfl

private theorem get_side [DecidableEq P] (w w' : W) (σ : Bool) (f f' : Index 1 R ↪ P)
    (h : ∀ A, FullPrefix t A → side m σ w (physical f A) = side m σ w' (physical f' A))
    (x y : Index 1 R) (hx : Past t x ∨ x = live R 0) (hy : Past t y ∨ y = live R 0) :
    block m w (f x) (f y) true true = block m w' (f' x) (f' y) true true := by
  by_cases hxy : x = y
  · subst y
    have hs : FullPrefix t {(x,true)} := by
      intro i hi
      rw [mem_singleton.mp hi]
      exact hx
    have hh := h _ hs
    rw [one_tag,one_tag,side_single,side_single] at hh
    exact Option.some.inj hh
  have hs : FullPrefix t {(x,true),(y,false),(y,true)} := by
    intro i hi
    rw [mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact hy
  have hh := h _ hs
  rw [two_tags,two_tags,side_pair _ _ _ _ _ _ (f.injective.ne hxy),
    side_pair _ _ _ _ _ _ (f'.injective.ne hxy)] at hh
  exact Option.some.inj hh

variable (hr : records (sampleMarks (panel m s)) t z = records (sampleMarks (panel m s)) t z')

include hr

private theorem get_row (A B : Support 1 R) (ha : FullPrefix t A) (hb : Old t B) :
    sampleMarks (panel m s) A B z = sampleMarks (panel m s) A B z' := by
  have he := congrFun (congrFun (congrArg Prod.fst hr) A) B
  simpa only [records,rowPrefix,ite_eq_left (And.intro ha hb),Option.some.injEq] using he

private theorem get_col (A B : Support 1 R) (ha : Old t A) (hb : FullPrefix t B) :
    sampleMarks (panel m s) A B z = sampleMarks (panel m s) A B z' := by
  have he := congrFun (congrFun (congrArg Prod.snd hr) A) B
  simpa only [records,colPrefix,ite_eq_left (And.intro ha hb),Option.some.injEq] using he

private theorem get_cross (x y : Index 1 R)
    (h : ((Past t x ∨ x = live R 0) ∧ Past t y) ∨ (Past t x ∧ (Past t y ∨ y = live R 0))) :
    Agree m z z' (.inl x) (.inr y) true true := by
  have ho (u : Index 1 R) (hu : Past t u) : Old t {(u,true)} := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact hu
  have hf (u : Index 1 R) (hu : Past t u ∨ u = live R 0) : FullPrefix t {(u,true)} := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact hu
  have he : sampleMarks (panel m s) {(x,true)} {(y,true)} z =
      sampleMarks (panel m s) {(x,true)} {(y,true)} z' := by
    rcases h with h|h
    · exact get_row hr _ _ (hf _ h.1) (ho _ h.2)
    exact get_col hr _ _ (ho _ h.1) (hf _ h.2)
  have hh := congrArg (fun a => a.2.2) he
  simp only [sampleMarks,panel,one_tag,cross_single,singleton_inj] at hh
  exact hh

variable [DecidableEq P]

private theorem get_left (x y : Index 1 R) (hx : Past t x ∨ x = live R 0)
    (hy : Past t y ∨ y = live R 0) : Agree m z z' (.inl x) (.inl y) true true := by
  exact get_side (m := m) z.1 z'.1 s.1 (rowEmbedding z.2) (rowEmbedding z'.2)
    (fun A ha => congrArg Prod.fst (get_row hr A ∅ ha (by simp [Old]))) _ _ hx hy

private theorem get_right (x y : Index 1 R) (hx : Past t x ∨ x = live R 0)
    (hy : Past t y ∨ y = live R 0) : Agree m z z' (.inr x) (.inr y) true true := by
  exact get_side (m := m) z.1 z'.1 s.2 (colEmbedding z.2) (colEmbedding z'.2)
    (fun B hb => congrArg (fun a => a.2.1) (get_col hr ∅ B (by simp [Old]) hb)) _ _ hx hy

theorem from_records (i j : Slots 1 R)
    (hi : SlotPast t i ∨ i = .inl (live R 0) ∨ i = .inr (live R 0)) (hj : SlotPast t j) :
    Agree m z z' i j true true := by
  rcases i with x|x
  · have hx : Past t x ∨ x = live R 0 := by simpa [SlotPast] using hi
    rcases j with y|y
    · exact get_left hr x y hx (.inl hj)
    exact get_cross hr x y (.inl ⟨hx,hj⟩)
  have hx : Past t x ∨ x = live R 0 := by simpa [SlotPast] using hi
  rcases j with y|y
  · exact (get_cross hr y x (.inr ⟨hj,hx⟩)).flip
  exact get_right hr x y hx (.inl hj)

theorem from_self (i : Slots 1 R)
    (hi : SlotPast t i ∨ i = .inl (live R 0) ∨ i = .inr (live R 0)) :
    Agree m z z' i i true true := by
  rcases i with x|x
  · have hx : Past t x ∨ x = live R 0 := by simpa [SlotPast] using hi
    exact get_left hr x x hx hx
  have hx : Past t x ∨ x = live R 0 := by simpa [SlotPast] using hi
  exact get_right hr x x hx hx

end UniversalClique.Native
