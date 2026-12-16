module

public import UniversalClique.TablePrefix

/-!
# A short public panel fits in the initial prefix

The short roles and rounding can be fixed before the array search.
The array can have additional synthetic positions and ordinary outsiders.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore
open scoped Classical

variable {n d k R s m D : ℕ} {P E B : Type} [Fintype P] [Fintype E]

theorem short_layout (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (U : Finset (Fin n))
    (hdj : Disjoint (univ.map a) O) (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (hO : O.card ≤ 2*s) (hP : n ≤ Fintype.card P) (τ : Fin d × Fin n ↪ E) :
    ∃ e : Layout n d R P E,
      (∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2) ∧
      (∀ q : Selection P E k R, ∀ z, restrictSample e q (.inr z) = q.1 (.inr (τ z))) ∧
      (∀ q : Selection P E k R, ∀ l, O.map (restrictSample e q) ⊆ outsiders hs f l q) ∧
      ∀ x ∈ U, ∃ i, At k e x i ∧ Available f s i (active O x) := by
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥O ≤ Fintype.card (Base s) by simpa [Base,two_mul] using hO)
  obtain ⟨e,he⟩ := place_roles (k := k) f a O U hdj hfull hP τ (β.trans (base hs))
    (fun _ j h => hf.disjoint hs (β j) ⟨_,h⟩)
  refine ⟨e,fun q => (he q).1,fun q => (he q).2.2,?_,?_⟩
  · intro q l i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    rw [(he q).2.1 ⟨x,hx⟩]
    exact outside_base hs f l q (β ⟨x,hx⟩)
  intro x hx
  have hx' : Sum.inl x ∈ univ.map a ∪ O := by
    rw [hfull]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  rcases mem_union.mp hx' with hx'|hx'
  · have hfalse : active O x = false := by simp [active,disjoint_left.mp hdj hx']
    obtain ⟨i,_,hi⟩ := mem_map.mp hx'
    refine ⟨target f i,?_,.inr ⟨hfalse,i,rfl⟩⟩
    intro q
    rw [← hi]
    exact congrArg (fun j : Fin m ↪ Fin k => j i) (he q).1
  exact ⟨base hs (β ⟨_,hx'⟩),fun q => (he q).2.1 ⟨_,hx'⟩,.inl (base_past hs _)⟩

/-- The layout works for every history length, setup, rounding and
projection to the short alphabet. The set of outside roles may have
odd cardinality and need not fill the prefix. -/
theorem short_public (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (U : Finset (Fin n))
    (hdj : Disjoint (univ.map a) O) (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (hO : O.card ≤ 2*s) (hP : n ≤ Fintype.card P) (hU : 2 ≤ U.card)
    (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) :
    ∃ e : Layout n d R P E,
      (∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2) ∧
      (∀ q : Selection P E k R, ∀ l, O.map (restrictSample e q) ⊆ outsiders hs f l q) ∧
      ∀ {u t L : ℕ} {X Y Z : Type} [Fintype X] [Inhabited Y] (l : ℕ) (hu : u ≤ t),
        L ≤ u → ∀ (b : FiniteScore.Sample n d k) (v : FiniteSetup k X)
          (p : X → Fin k → X → ℝ) (r : ℝ → Y) (π : Y → Z),
        let H := panel (t := t) e b (v.mixMark p b U (π ∘ r)) O L
        PublicOn hs f l H ∧ Reads (multiAnnouncement (P := P) ι hu v p r hs f l) H := by
  obtain ⟨e,he,hz,ho,h⟩ := short_layout (k := k) hs f hf a O U hdj hfull hO hP (σ.trans ι)
  refine ⟨e,he,ho,?_⟩
  intro u t L X Y Z _ _ l hu hL b v p r π H
  have hr := prefix_reads hs f l σ ι hu v p r π e b U O hU hL (hfull ▸ subset_union_right) hz h
  exact ⟨(multi_public (P := P) ι hu v p r hs f l).of_reads hr,hr⟩

end UniversalClique.Native.Table
