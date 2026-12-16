module

public import UniversalClique.AssignmentRestriction

/-!
# Placing all outside roles of the split comparison

There are two sides of the first prefix and one copy of each past
row of the second grid. Every one of these slots gets a distinct key.
The same layout can reserve prescribed synthetic addresses separately.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore
open scoped Classical

variable {n m d s k R D l : ℕ} {P E : Type}

def combine {I J K : Type} (a : I ↪ K) (b : J ↪ K) (h : ∀ i j, a i ≠ b j) :
    I ⊕ J ↪ K where
  toFun := Sum.elim a b
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (a.injective e)
    · exact False.elim (h i j e)
    · exact False.elim (h j i e.symm)
    exact congrArg Sum.inr (b.injective e)

variable (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f) (hl : l ≤ D)

def pastSlots (f : Slots m D ↪ Slots 1 R) (hl : l ≤ D) : Fin l × Fin m ↪ Slots 1 R where
  toFun z := f (.inl (some (Fin.castLE hl z.1),z.2))
  inj' := by
    intro x y h
    have he := Sum.inl.inj (f.injective h)
    have hr := Option.some.inj (congrArg Prod.fst he)
    have hj := congrArg Prod.snd he
    exact Prod.ext (Fin.ext (congrArg (@Fin.val D) hr)) hj

abbrev OutsideIndex (s l m : ℕ) := Base s ⊕ Fin l × Fin m

def outsideSlots (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f) (hl : l ≤ D) :
    OutsideIndex s l m ↪ Slots 1 R :=
  combine (base hs) (pastSlots f hl) fun i _ h => hf.disjoint hs i ⟨_,h.symm⟩

include hf hl in
theorem outsiders_eq (q : Selection P E k R) :
    outsiders hs f l q =
      univ.image (fun i => q.1 (.inl (q.2 (outsideSlots hs f hf hl i)))) := by
  ext x
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp h
    obtain ⟨r,hr,hr'⟩ := (mem_filter.mp hi).2
    change i = some r at hr
    subst i
    exact mem_image.mpr ⟨.inr (⟨r.val,hr'⟩,j),mem_univ _,rfl⟩
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rcases i with i|⟨i,j⟩
  · exact outside_base hs f l q i
  exact outside_row hs f l q (some (Fin.castLE hl i),j) ⟨_,rfl,i.isLt⟩

include hf hl in
theorem outsiders_card (q : Selection P E k R) :
    (outsiders hs f l q).card = 2*s + l*m := by
  rw [outsiders_eq hs f hf hl q,card_image_of_injective]
  · simp [OutsideIndex,Base,two_mul]
  intro i j h
  exact (outsideSlots hs f hf hl).injective (q.2.injective (Sum.inl.inj (q.1.injective h)))

private def targetSlot (f : Slots m D ↪ Slots 1 R) : Fin m ↪ Slots 1 R where
  toFun := target f
  inj' _ _ h := congrArg Prod.snd (Sum.inl.inj (f.injective h))

private theorem target_ne_outside (i : Fin m) (z : OutsideIndex s l m) :
    targetSlot f i ≠ outsideSlots hs f hf hl z := by
  rcases z with j|⟨j,r⟩
  · exact fun h => hf.disjoint hs j ⟨_,h⟩
  intro h
  have hh : (none : Option (Fin D)) = some (Fin.castLE hl j) :=
    congrArg Prod.fst (Sum.inl.inj (f.injective h))
  cases hh

/-- Prescribe the target slots and any injection of the ordinary
background roles into the remaining slots, including a partial prefix. -/
theorem place_roles [Fintype P] [Fintype E] (a : Fin m ↪ Role n d)
    (B : Finset (Role n d)) (U : Finset (Fin n))
    (hdj : Disjoint (univ.map a) B) (hu : univ.map a ∪ B = FiniteScore.native d U)
    (hP : n ≤ Fintype.card P) (σ : Fin d × Fin n ↪ E)
    (g : ↥B ↪ Slots 1 R) (hg : ∀ i j, target f i ≠ g j) :
    ∃ e : Layout n d R P E, ∀ q : Selection P E k R,
      a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (∀ i : ↥B, restrictSample e q i.val = q.1 (.inl (q.2 (g i)))) ∧
      ∀ i, restrictSample e q (.inr i) = q.1 (.inr (σ i)) := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Role n d) ≤ Fintype.card (P ⊕ E) by
      have hσ := Fintype.card_le_of_embedding σ
      simp only [Role,Fintype.card_sum,Fintype.card_fin]
      exact Nat.add_le_add hP hσ)
  let A := combine a (Function.Embedding.subtype (· ∈ B)) fun i j h =>
    disjoint_left.mp hdj (mem_map.mpr ⟨i,mem_univ _,h⟩) j.property
  let C := combine (targetSlot f) g hg
  let syn : Fin d × Fin n ↪ Role n d := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  have hsep (i) (j) : A i ≠ syn j := by
    have h : A i ∈ FiniteScore.native d U := by
      rw [← hu]
      cases i with
      | inl r => exact mem_union_left _ (mem_map.mpr ⟨r,mem_univ _,rfl⟩)
      | inr r => exact mem_union_right _ r.property
    intro he
    rw [he] at h
    obtain ⟨_,_,he'⟩ := mem_map.mp h
    cases he'
  let source := (combine A syn hsep).trans b
  let dest := fun u : Assignment 1 R P => (C.trans u).sumMap σ
  choose π hπ using fun u => Equiv.Perm.exists_extending_pair source (dest u)
    source.injective (dest u).injective
  let e : Layout n d R P E := fun u => b.trans (π u).toEmbedding
  refine ⟨e,fun q => ?_⟩
  have h (i) : restrictSample e q (a i) = keyTargets q.1 f q.2 i :=
    congrArg q.1 (hπ q.2 (.inl (.inl i)))
  exact ⟨Function.Embedding.ext h,fun i => congrArg q.1 (hπ q.2 (.inl (.inr i))),
    fun i => congrArg q.1 (hπ q.2 (.inr i))⟩

include hf hl in
/-- The role prefix is arbitrary. The only restrictions are the
cardinalities and the partition of the ordinary positions. -/
theorem ordered_outside_layout [Fintype P] [Fintype E] (a : Fin m ↪ Role n d)
    (B : Finset (Role n d)) (U : Finset (Fin n)) (hB : B.card = 2*s + l*m)
    (hdj : Disjoint (univ.map a) B) (hu : univ.map a ∪ B = FiniteScore.native d U)
    (hP : n ≤ Fintype.card P) (σ : Fin d × Fin n ↪ E) :
    ∃ (e : Layout n d R P E) (β : ↥B ≃ OutsideIndex s l m), ∀ q : Selection P E k R,
      a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (univ.map a).map (restrictSample e q) = selected f q ∧
      B.map (restrictSample e q) = outsiders hs f l q ∧
      (∀ i : ↥B, restrictSample e q i.val = q.1 (.inl (q.2 (outsideSlots hs f hf hl (β i))))) ∧
      ∀ i, restrictSample e q (.inr i) = q.1 (.inr (σ i)) := by
  let β : ↥B ≃ OutsideIndex s l m := Fintype.equivOfCardEq
    (by simp [OutsideIndex,Base,hB,two_mul])
  obtain ⟨e,he⟩ := place_roles (k := k) f a B U hdj hu hP σ
    (β.toEmbedding.trans (outsideSlots hs f hf hl)) (fun i j => target_ne_outside hs f hf hl i (β j))
  refine ⟨e,β,fun q => ?_⟩
  obtain ⟨ht,hb,hσ⟩ := he q
  refine ⟨ht,by rw [map_map,ht]; rfl,?_,hb,hσ⟩
  rw [outsiders_eq hs f hf hl q]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_image.mpr ⟨β ⟨i,hi⟩,mem_univ _,(hb ⟨i,hi⟩).symm⟩
  intro hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,rfl⟩ := β.surjective i
  exact mem_map.mpr ⟨j.val,j.property,hb j⟩

include hf hl in
/-- The role prefix is arbitrary. The only restrictions are the
cardinalities and the partition of the ordinary positions. -/
theorem outside_layout [Fintype P] [Fintype E] (a : Fin m ↪ Role n d)
    (B : Finset (Role n d)) (U : Finset (Fin n)) (hB : B.card = 2*s + l*m)
    (hdj : Disjoint (univ.map a) B) (hu : univ.map a ∪ B = FiniteScore.native d U)
    (hP : n ≤ Fintype.card P) (σ : Fin d × Fin n ↪ E) :
    ∃ e : Layout n d R P E, ∀ q : Selection P E k R,
      a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (univ.map a).map (restrictSample e q) = selected f q ∧
      B.map (restrictSample e q) = outsiders hs f l q ∧
      ∀ i, restrictSample e q (.inr i) = q.1 (.inr (σ i)) := by
  obtain ⟨e,_,he⟩ := ordered_outside_layout (k := k) hs f hf hl a B U hB hdj hu hP σ
  exact ⟨e,fun q => ⟨(he q).1,(he q).2.1,(he q).2.2.1,(he q).2.2.2.2⟩⟩

end UniversalClique.Native
