module

public import UniversalClique.TableBlock

/-!
# Simultaneous placement for reading array records

The public panel admits zero copies only at the outside positions.
Enlarging the set by any subset of targets also enables exactly those
targets for the corresponding private observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore
open scoped Classical

variable {n d k m D R s l : ℕ} {P E : Type}

private theorem role_slot {e : Layout n d R P E} {U : Finset (Fin n)} {T : Finset (Role n d)}
    {i : Slots 1 R} {f : Bool} (x : Role n d) (hx : x ∈ FiniteScore.native d U)
    (ht : f = true → x ∈ T)
    (he : ∀ q : Selection P E k R, restrictSample e q x = q.1 (.inl (q.2 i))) :
    SlotAt k e U T i f := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
  exact ⟨j,hj,ht,he⟩

structure Positions (k : ℕ) (e : Layout n d R P E) (U : Finset (Fin n))
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) : Prop where
  prior : ∀ T, O ⊆ T → ∀ i, SlotAt k e U T (base hs i) true
  past : ∀ T, O ⊆ T → ∀ i, Past l i → SlotAt k e U T (f (.inl i)) true
  live : ∀ T i g, (g = true → a i ∈ T) → SlotAt k e U T (target f i) g

theorem positions_exist [Fintype P] [Fintype E] (hs : s ≤ R)
    (f : Slots m D ↪ Slots 1 R) (hf : Placed s f) (hl : l ≤ D)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (U : Finset (Fin n))
    (hO : O.card = 2*s + l*m) (hdj : Disjoint (univ.map a) O)
    (hu : univ.map a ∪ O = FiniteScore.native d U)
    (hP : n ≤ Fintype.card P) (σ : Fin d × Fin n ↪ E) :
    ∃ e : Layout n d R P E, Positions k e U hs f l a O ∧
      ∀ q : Selection P E k R,
        a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
        (univ.map a).map (restrictSample e q) = selected f q ∧
        O.map (restrictSample e q) = outsiders hs f l q ∧
        ∀ i, restrictSample e q (.inr i) = q.1 (.inr (σ i)) := by
  obtain ⟨e,β,he⟩ := ordered_outside_layout (k := k) hs f hf hl a O U hO hdj hu hP σ
  refine ⟨e,?_,fun q => ⟨(he q).1,(he q).2.1,(he q).2.2.1,(he q).2.2.2.2⟩⟩
  have outside (T) (hT : O ⊆ T) (i : OutsideIndex s l m) :
      SlotAt k e U T (outsideSlots hs f hf hl i) true := by
    obtain ⟨j,rfl⟩ := β.surjective i
    exact role_slot j.val (by rw [← hu]; exact mem_union_right _ j.property)
      (fun _ => hT j.property) (fun q => (he q).2.2.2.1 j)
  refine ⟨fun T hT i => outside T hT (.inl i),?_,?_⟩
  · rintro T hT ⟨w,i⟩ ⟨r,hr,hr'⟩
    change w = some r at hr
    subst w
    exact outside T hT (.inr (⟨r.val,hr'⟩,i))
  intro T i g hg
  apply role_slot (a i) _ hg
  · exact fun q => congrArg (fun j : Fin m ↪ Fin k => j i) (he q).1
  rw [← hu]
  exact mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

end UniversalClique.Native.Table
