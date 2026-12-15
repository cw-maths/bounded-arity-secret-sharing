module

public import UniversalClique.MixtureCost

/-!
# Revealing a prefix and retaining selected keys

All observations use the original setup's draw. We reveal the keys in R
as part of the public view and retain a list indexed by an embedding e.
For a target T in the list we use the original message for its image.
-/

@[expose] public section

namespace UniversalClique.Setup

open Finset

variable {b k : ℕ} (u : Setup b) (e : Fin k ↪ Fin b) (R : Finset (Fin b))

/-- Publicly disclose R and use the keys indexed by e. Correctness below
requires the disclosed keys to be disjoint from this list. -/
def rekey : Setup k where
  Ω := u.Ω
  countableΩ := u.countableΩ
  μ := u.μ
  secret := u.secret
  fair := u.fair
  Alphabet i := u.Alphabet (e i)
  countableAlphabet i := u.countableAlphabet _
  share i := u.share (e i)
  entropyFinite := u.entropyFinite
  Public := u.Public × (∀ i : R, u.Alphabet i.val)
  countablePublic := by
    let := u.countablePublic
    let (i : R) : Countable (u.Alphabet i.val) := u.countableAlphabet _
    infer_instance
  z := u.givenKeys R
  Message T := u.Message (T.map e)
  countableMessage T := u.countableMessage _
  msg T := u.msg (T.map e)

/-- The tuple of all disclosed and selected keys has exactly the same
fibers as the original observation of their union. -/
theorem rekey_givenKeys_fibers (A : Finset (Fin k)) (x y : u.Ω) :
    (u.rekey e R).givenKeys A x = (u.rekey e R).givenKeys A y ↔
      u.givenKeys (R ∪ A.map e) x = u.givenKeys (R ∪ A.map e) y := by
  change (u.givenKeys R x, (u.rekey e R).toDeal.view A x) =
    (u.givenKeys R y, (u.rekey e R).toDeal.view A y) ↔ _
  simp only [givenKeys, Prod.mk.injEq, Deal.view_eq_iff]
  constructor
  · rintro ⟨⟨hz, hR⟩, hA⟩
    refine ⟨hz, fun p hp => ?_⟩
    rcases mem_union.mp hp with hr | ha
    · exact hR p hr
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    exact congrFun hA ⟨i, hi⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨hz, fun p hp => h p (mem_union_left _ hp)⟩,
      funext fun i => h (e i.val) (mem_union_right _ (mem_map_of_mem e i.property))⟩

private theorem givenKeys_mono {A B : Finset (Fin b)} (h : A ⊆ B) :
    (u.givenKeys A).FactorsThrough (u.givenKeys B) := by
  intro x y he
  have hz := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  exact Prod.ext hz (u.toDeal.view_eq_iff.mpr fun i hi =>
    u.toDeal.view_eq_iff.mp hv i (h hi))

/-- The exposed prefix is among the original outsiders for every retained
target. Privacy therefore follows from the original outsider guarantee. -/
theorem rekey_implements (h : u.Implements) (hR : ∀ p, e p ∉ R) :
    (u.rekey e R).Implements := by
  constructor
  · apply h.1.of_factors
    intro x y he
    exact (u.rekey_givenKeys_fibers e R univ x y).mpr (u.givenKeys_mono
      (subset_univ _) he)
  intro T hT
  have hh := h.2 (T.map e) (by simpa using hT)
  constructor
  · intro i hi j hj hij
    apply (hh.1 (e i) (mem_map_of_mem e hi) (e j) (mem_map_of_mem e hj)
      (e.injective.ne hij)).of_factors
    intro x y he
    have he' := congrArg Prod.snd he
    exact Prod.ext (congrArg (fun z => z.1.1) he) he'
  · intro i hi
    have hsub : R ∪ (insert i Tᶜ).map e ⊆ insert (e i) (T.map e)ᶜ := by
      intro p hp
      rcases mem_union.mp hp with hr | hm
      · apply mem_insert_of_mem
        apply mem_compl.mpr
        rintro ha
        obtain ⟨q, _, rfl⟩ := mem_map.mp ha
        exact hR q hr
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hm
      rcases mem_insert.mp hq with rfl | hout
      · exact mem_insert_self _ _
      apply mem_insert_of_mem
      apply mem_compl.mpr
      intro he
      obtain ⟨r, hr, her⟩ := mem_map.mp he
      exact mem_compl.mp hout (e.injective her ▸ hr)
    apply (hh.2 (e i) (mem_map_of_mem e hi)).of_factors
    intro x y he
    have he' := congrArg Prod.snd he
    exact Prod.ext ((u.rekey_givenKeys_fibers e R _ x y).mpr
      (u.givenKeys_mono hsub (congrArg Prod.fst he))) he'

theorem rekey_dependence (i j : Fin k) (A : Finset (Fin k)) :
    (u.rekey e R).dependence i j A = u.dependence (e i) (e j) (R ∪ A.map e) := by
  unfold dependence
  exact cmi_of_same_fibers u.μ u.entropyFinite (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (u.rekey_givenKeys_fibers e R A)

theorem rekey_messageCost (T : Finset (Fin k)) (i : Fin k) (A : Finset (Fin k)) :
    (u.rekey e R).messageCost T i A = u.messageCost (T.map e) (e i) (R ∪ A.map e) := by
  unfold messageCost
  exact cmi_of_same_fibers u.μ u.entropyFinite (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (u.rekey_givenKeys_fibers e R A)

end UniversalClique.Setup
