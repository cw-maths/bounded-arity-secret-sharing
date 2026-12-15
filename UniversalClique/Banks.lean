module

public import UniversalClique.Extraction

/-!
# Extraction with two independently specified lower banks

The public coalition includes the guards, the stage selector, the two
lower banks and any previously revealed data away from the active group.
Only the sizes, freshness and final label sums constrain the helpers.
No independence of physical share values is assumed.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

variable {k : ℕ}

/-- The public coalition before the two helpers are added. -/
def bankPublic (s : Row k → Offset k) (i : Stage k) (H : Bool → Finset (Helper k))
    (D : Finset (Participant k)) : Finset (Participant k) :=
  (D ∪ univ.image (fun p => guardAt p (s p))) ∪
    insert (selector i) ((H false).image (helper false) ∪ (H true).image (helper true))

/-- Data from the chosen group alter neither the guards nor the selector nor
the two bank contents. Membership in the chosen group is exactly A. -/
theorem bankPublic_summary (s : Row k → Offset k) (i : Stage k) (j : Offset k)
    (H : Bool → Finset (Helper k)) (D : Finset (Participant k))
    (hD : ∀ z ∈ D, ∃ p c, z = data p c) (hout : ∀ p, site s j p ∉ D)
    (A : Finset (Row k)) :
    FixedSelection (bankPublic s i H D ∪ A.image (site s j)) s i ∧
    (∀ side, bank (bankPublic s i H D ∪ A.image (site s j)) side = H side) ∧
    (∀ p, site s j p ∈ bankPublic s i H D ∪ A.image (site s j) ↔ p ∈ A) := by
  have he (z) : (Sum.inr z : Participant k) ∉ D := by
    intro hz
    obtain ⟨p, c, h⟩ := hD _ hz
    cases h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p z
    simp [bankPublic, guardAt, selector, helper, site, data, he, eq_comm]
  · intro a
    simp [bankPublic, guardAt, selector, helper, site, data, he]
  · intro side
    ext x
    cases side <;> simp [bankPublic, guardAt, selector, helper, site, data, he]
  · intro p
    have hp : site s j p ∉ bankPublic s i H D := by
      simp only [bankPublic, mem_union, hout p, false_or]
      simp [site, data, guardAt, selector, helper]
    rw [mem_union, or_iff_right hp, mem_image]
    constructor
    · rintro ⟨q, hq, heq⟩
      exact (site_injective s heq).2 ▸ hq
    · exact fun h => ⟨p, h, rfl⟩

/-- The messages for all targets are the prescribed pairs of extra helpers.
The base deal, the lower helpers and the disclosed data remain the same. -/
theorem banks_implements (code : Codec k) (d : Deal (Participant k))
    (hfin : pmfEntropy d.μ ≠ ⊤) (hd : d.Perfect (authorized code))
    (s : Row k → Offset k) (i : Stage k) (j : Offset k)
    (H : Bool → Finset (Helper k)) (D : Finset (Participant k))
    (x y : Finset (Row k) → Helper k)
    (hD : ∀ z ∈ D, ∃ p c, z = data p c) (hout : ∀ p, site s j p ∉ D)
    (hsize : ∀ side, (H side).card + 1 = threshold i)
    (hx : ∀ T, x T ∉ H false) (hy : ∀ T, y T ∉ H true)
    (hreq : ∀ T, code (residue (insert (x T) (H false)),
      residue (insert (y T) (H true))) = (j, T)) :
    (readSetup d hfin (bankPublic s i H D) (site s j)
      (fun T => helper false (x T)) (fun T => helper true (y T))).Implements := by
  apply readSetup_implements d hfin hd
  · obtain ⟨hs, hb, _⟩ := bankPublic_summary s i j H D hD hout univ
    apply hs.lower code
    rw [hb false, ← hsize false]
    exact Nat.lt_succ_self _
  intro T A
  obtain ⟨hs, hb, ha⟩ := bankPublic_summary s i j H D hD hout A
  let B := bankPublic s i H D ∪ A.image (site s j)
  have hc : ∀ side, (bank (activate B (x T) (y T)) side).card = threshold i := by
    intro side
    cases side <;> simp [B, hb, card_insert_of_notMem (hx T), card_insert_of_notMem (hy T), hsize]
  have hr : requested code (activate B (x T) (y T)) = (j, T) := by
    simp [requested, B, hb, hreq T]
  refine ((hs.activate (x T) (y T)).middle code hc hr).trans ?_
  have hmem (p : Row k) : site s j p ∈ activate B (x T) (y T) ↔ p ∈ A := by
    simpa [activate, B, site, data, helper] using ha p
  change clique T (fun p => site s j p ∈ activate B (x T) (y T)) ↔ _
  simp only [clique, hmem]

end UniversalClique
