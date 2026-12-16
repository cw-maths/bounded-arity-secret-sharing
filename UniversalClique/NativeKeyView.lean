module

public import UniversalClique.NativeKeyTable

/-!
# Reading a rounded likelihood display from native marks

The physical injection may vary across outcomes. Every coordinate used
by the finite likelihood predictor can be recovered without seeing that
injection. The same claim holds if some ordinary zero copies are replaced
by specified probes and the remaining zero copies are enabled.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset FiniteScore
open scoped Classical

namespace Native

variable {n d k t : ℕ} {X : Type}

/-- Evaluate the scores with the chosen copies at ordinary indices
and with synthetic probes at all remaining indices. -/
def selectCopies (e : Sample n d k) (w : KeyDraw k t X) (g : Fin n → Option (Fin t)) :
    X × (Fin k → X) :=
  (w.1.1,fun u => if h : ∃ x : Fin n, e (.inl x) = u then
    atCopy w u (some (g h.choose)) else w.2 0 u)

theorem selectCopies_left (e : Sample n d k) (w : KeyDraw k t X) (g : Fin n → Option (Fin t))
    (x : Fin n) :
    (selectCopies e w g).2 (e (.inl x)) = atCopy w (e (.inl x)) (some (g x)) := by
  have h : ∃ y : Fin n, e (.inl y) = e (.inl x) := ⟨x,rfl⟩
  simp only [selectCopies,dite_eq_left h,show h.choose = x from
    Sum.inl.inj (e.injective h.choose_spec)]

theorem selectCopies_right (e : Sample n d k) (w : KeyDraw k t X) (g : Fin n → Option (Fin t))
    (j : Fin d × Fin n) :
    (selectCopies e w g).2 (e (.inr j)) = w.2 0 (e (.inr j)) := by
  have h : ¬ ∃ x : Fin n, e (.inl x) = e (.inr j) := by
    rintro ⟨x,hx⟩
    cases e.injective hx
  simp only [selectCopies,dite_eq_right h]

private theorem cover_two {U A : Finset (Fin n)} (hu : U.Nonempty) (hs : A ⊆ U)
    (ha : A.card ≤ 2) : ∃ x ∈ U, ∃ y ∈ U, A ⊆ {x,y} := by
  have h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases h with h|h|h
  · obtain ⟨x,hx⟩ := hu
    exact ⟨x,hx,x,hx,by simp [card_eq_zero.mp h]⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    have hx := hs (mem_singleton_self _)
    exact ⟨x,hx,x,hx,by simp⟩
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  exact ⟨x,hs (by simp),y,hs (by simp),Subset.rfl⟩

def synthetic (A : Finset (Role n d)) : Finset (Fin d × Fin n) :=
  univ.filter fun a => .inr a ∈ A

def selectAt (A : Finset (Role n d)) (g : Fin n → Option (Fin t)) (x : Fin n) :
    Choice t := if .inl x ∈ A then some (g x) else none

private theorem allowed_selectAt (A : Finset (Role n d)) (g : Fin n → Option (Fin t))
    (x : Fin n) (a : Bool) (h : g x = none → a = true) :
    allowed a (selectAt A g x) = selectAt A g x := by
  unfold selectAt
  split
  · cases he : g x with
    | none => simp [allowed,h he]
    | some _ => rfl
  rfl

private theorem columns_selectAt (e : Sample n d k) (A : Finset (Role n d))
    (g : Fin n → Option (Fin t)) (x y : Fin n) (h : ordinary A ⊆ {x,y}) :
    columns e x y (synthetic A) (selectAt A g x) (if x = y then none else selectAt A g y) =
      A.map e := by
  have hk (x : Fin n) (u : Fin k) :
      u ∈ keysAt (e (.inl x)) (selectAt A g x) ↔ .inl x ∈ A ∧ u = e (.inl x) := by
    by_cases hx : .inl x ∈ A <;> simp [keysAt,selectAt,hx]
  have hj (u : Fin k) :
      u ∈ keysAt (e (.inl y)) (if x = y then none else selectAt A g y) ↔
      x ≠ y ∧ .inl y ∈ A ∧ u = e (.inl y) := by
    by_cases hxy : x = y
    · simp [hxy,keysAt]
    simp [hxy,hk]
  ext u
  rw [columns,mem_union,mem_union,hk,hj,mem_map,mem_map]
  constructor
  · rintro ((⟨a,ha,he⟩|⟨hx,hx'⟩)|⟨_,hy,hy'⟩)
    · exact ⟨.inr a,(mem_filter.mp ha).2,he⟩
    · exact ⟨.inl x,hx,hx'.symm⟩
    · exact ⟨.inl y,hy,hy'.symm⟩
  rintro ⟨a,ha,rfl⟩
  rcases a with i|j
  · rcases mem_insert.mp (h ((mem_ordinary i).mpr ha)) with rfl|hi
    · exact Or.inl (Or.inr ⟨ha,rfl⟩)
    obtain rfl := mem_singleton.mp hi
    by_cases he : x = i
    · subst x
      exact Or.inl (Or.inr ⟨ha,rfl⟩)
    exact Or.inr ⟨he,ha,rfl⟩
  exact Or.inl (Or.inl ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩)

private theorem copies_selectAt (e : Sample n d k) (A : Finset (Role n d))
    (g : Fin n → Option (Fin t)) (x y : Fin n) (h : ordinary A ⊆ {x,y}) (w : KeyDraw k t X) :
    observe (A.map e)
      (copies w e x y (selectAt A g x) (if x = y then none else selectAt A g y)) =
      observe (A.map e) (selectCopies e w g) := by
  apply (observe_eq _ _ _).mpr
  refine ⟨rfl,?_⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  rcases i with i|j
  · rw [selectCopies_left]
    rcases mem_insert.mp (h ((mem_ordinary i).mpr hi)) with rfl|hi'
    · simp [copies,selectAt,hi]
    obtain rfl := mem_singleton.mp hi'
    by_cases he : x = i
    · subst x
      simp [copies,selectAt,hi]
    have hn : e (.inl i) ≠ e (.inl x) := e.injective.ne (by simp [Ne.symm he])
    simp [copies,Function.update_of_ne hn,he,selectAt,hi]
  have hn (x : Fin n) : e (.inr j) ≠ e (.inl x) := e.injective.ne (by simp)
  simp only [copies,Function.update_of_ne (hn _),selectCopies_right]

end Native

namespace FiniteSetup

open Native

variable {n d k t : ℕ} {X Z : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (r : ℝ → Z)

theorem keyTable_entry (e : Sample n d k) (w : KeyDraw k t X)
    (A : Finset (Role n d)) (g : Fin n → Option (Fin t)) (x y : Fin n)
    (a b : Bool) (hx : g x = none → a = true) (hy : g y = none → b = true)
    (h : ordinary A ⊆ {x,y}) :
    v.keyTable p t e r w x y a b (synthetic A) (selectAt A g x) (selectAt A g y) =
      r (v.likelihood n d p A (e,selectCopies e w g)) := by
  rw [likelihood_ratio]
  simp only [keyTable,allowed_selectAt A g x a hx,allowed_selectAt A g y b hy,
    columns_selectAt e A g x y h]
  exact congrArg r (reads_ratio _ _ _ _ _ (copies_selectAt e A g x y h w))

/-- All visible coordinates are recovered from the endpoint tables.
The repeated endpoint case supplies unary and synthetic-only scores. -/
theorem keyTable_view (c : Z → ℝ) (U : Finset (Fin n)) (hU : U.Nonempty)
    (g : Fin n → Option (Fin t)) (a : Fin n → Bool) (ha : ∀ i ∈ U, g i = none → a i = true)
    (e e' : Sample n d k) (w w' : KeyDraw k t X)
    (he : ∀ x ∈ U, ∀ y ∈ U, v.keyTable p t e r w x y (a x) (a y) =
      v.keyTable p t e' r w' x y (a x) (a y)) :
    view (rounded (c ∘ r) (v.likelihood n d p)) U d (e,selectCopies e w g) =
    view (rounded (c ∘ r) (v.likelihood n d p)) U d (e',selectCopies e' w' g) := by
  funext A
  by_cases hv : Visible U d A
  · obtain ⟨x,hx,y,hy,hxy⟩ := cover_two hU hv.1 hv.2.1
    simp only [view,ite_eq_left hv,rounded,Function.comp_apply]
    rw [← v.keyTable_entry p r e w A g x y _ _ (ha x hx) (ha y hy) hxy,
      ← v.keyTable_entry p r e' w' A g x y _ _ (ha x hx) (ha y hy) hxy,
      he x hx y hy]
  simp only [view,ite_eq_right hv]

end FiniteSetup
end UniversalClique
