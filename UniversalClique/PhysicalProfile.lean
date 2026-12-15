module

public import UniversalClique.WideProfile
public import UniversalClique.KeyCost

/-!
# Conditional entropy under public mixing and physical observations

Taking conditional entropy given a public choice commutes with averaging
over that choice. For a setup read from physical shares, the conditioning
collection is precisely the base coalition and the selected key holders.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

namespace Setup

variable {I : Type} [Fintype I] {k : ℕ} (p : PMF I) (u : I → Setup k)

theorem mix_keyH (A : Finset (Fin k)) :
    (mix p u).keyH A = ∑ i, (p i).toReal * (u i).keyH A := by
  have h1 := taggedLaw_view_entropy p (fun i => (u i).μ) (fun i => (u i).entropyFinite)
    ((mix p u).givenKeys A) (fun _ _ e => congrArg (fun t => t.1.1) e)
  have h2 := taggedLaw_view_entropy p (fun i => (u i).μ) (fun i => (u i).entropyFinite)
    (mix p u).z (fun _ _ e => congrArg (fun t => t.1) e)
  unfold keyH
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sub]
  congr 2
  · apply entropy_of_same_fibers _ (u i).entropyFinite
    intro a c
    simp [givenKeys, Deal.view_eq_iff, mix]
  · apply entropy_of_same_fibers _ (u i).entropyFinite
    intro a c
    simp [mix]

/-- Conditional total correlation averages over the publicly known setup. -/
theorem mix_TC :
    (∑ j : Fin k, (mix p u).keyH {j}) - (mix p u).keyH univ =
      ∑ i, (p i).toReal * ((∑ j : Fin k, (u i).keyH {j}) - (u i).keyH univ) := by
  simp only [mix_keyH, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_comm]

end Setup

variable {P : Type} [DecidableEq P] {n : ℕ} (d : Deal P) (hfin : pmfEntropy d.μ ≠ ⊤)
  (B : Finset P) (Y : Fin n → P) (X X' : Finset (Fin n) → P)

private theorem readSetup_givenKeys_fibers (A : Finset (Fin n)) (a c : d.Ω) :
    (readSetup d hfin B Y X X').givenKeys A a = (readSetup d hfin B Y X X').givenKeys A c ↔
      d.view (B ∪ A.image Y) a = d.view (B ∪ A.image Y) c := by
  change (d.view B a, (readSetup d hfin B Y X X').toDeal.view A a) =
    (d.view B c, (readSetup d hfin B Y X X').toDeal.view A c) ↔ _
  simp only [Prod.mk.injEq, Deal.view_eq_iff, mem_union, mem_image, readSetup]
  grind

theorem readSetup_keyH (A : Finset (Fin n)) :
    (readSetup d hfin B Y X X').keyH A = d.condH B (A.image Y) := by
  rw [Deal.condH, union_comm]
  exact congrArg₂ (· - ·) (entropy_of_same_fibers d.μ hfin
    (readSetup_givenKeys_fibers d hfin B Y X X' A)) rfl

/-- The residual entropy of the message is the cost of adjoining the
two helpers to the observation of the base and the selected keys. -/
theorem readSetup_remaining (T A : Finset (Fin n)) :
    (readSetup d hfin B Y X X').remaining T A =
      d.H (insert (X T) (insert (X' T) (B ∪ A.image Y))) - d.H (B ∪ A.image Y) := by
  refine congrArg₂ (· - ·) ?_ (entropy_of_same_fibers d.μ hfin
    (readSetup_givenKeys_fibers d hfin B Y X X' A))
  apply entropy_of_same_fibers d.μ hfin
  intro a c
  change ((d.share (X T) a, d.share (X' T) a), (readSetup d hfin B Y X X').givenKeys A a) =
    ((d.share (X T) c, d.share (X' T) c), (readSetup d hfin B Y X X').givenKeys A c) ↔ _
  simp only [Prod.mk.injEq, readSetup_givenKeys_fibers, Deal.view_eq_iff, mem_insert]
  grind

theorem readSetup_messageCost (T : Finset (Fin n)) (i : Fin n) (A : Finset (Fin n)) :
    (readSetup d hfin B Y X X').messageCost T i A =
      (d.H (insert (X T) (insert (X' T) (B ∪ A.image Y))) - d.H (B ∪ A.image Y)) -
      (d.H (insert (X T) (insert (X' T) (insert (Y i) (B ∪ A.image Y)))) -
        d.H (insert (Y i) (B ∪ A.image Y))) := by
  rw [Setup.messageCost_drop, readSetup_remaining, readSetup_remaining, image_insert, union_insert]

end UniversalClique
