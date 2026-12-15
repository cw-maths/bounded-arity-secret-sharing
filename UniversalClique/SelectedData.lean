module

public import UniversalClique.PhysicalBudget

/-!
# Data before and at a selected group

For the physical row labels the selected sites are fresh relative to the
row prefixes. Advancing all prefixes adds precisely the selected sites.
-/

@[expose] public section

namespace UniversalClique.PhysicalBudget

open SubmodularBudget Finset

variable {k : ℕ} (s : Row k → Offset k) (j : Offset k)

/-- All data strictly before the selected column in each row. -/
def prior : Finset (Participant k) := past dataAt (pos s j.val)

theorem prior_data : ∀ z ∈ prior s j, ∃ p c, z = data p c := by
  intro z hz
  simp only [prior, past, mem_biUnion, mem_univ, true_and, mem_image] at hz
  obtain ⟨p, c, _, rfl⟩ := hz
  unfold dataAt
  exact ⟨p, _, rfl⟩

theorem site_not_prior : ∀ p, site s j p ∉ prior s j := by
  intro p hp
  simp only [prior, past, mem_biUnion, mem_univ, true_and, mem_image, mem_range] at hp
  obtain ⟨q, c, hc, he⟩ := hp
  simp only [dataAt, site, data, Sum.inl.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, hcol⟩ := he
  have hval : c % (2 * width k) = pos s j.val q := congrArg Fin.val hcol
  exact (not_lt_of_ge (Nat.mod_le c (2 * width k))) (hval ▸ hc)

theorem advance_eq :
    past dataAt (advance (pos s j.val) univ) = univ.image (site s j) ∪ prior s j := by
  ext z
  simp only [prior, past, advance, mem_biUnion, mem_univ, ite_true, true_and,
    mem_image, mem_range, mem_union]
  constructor
  · rintro ⟨p, c, hc, rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with h | rfl
    · exact Or.inr ⟨p, c, h, rfl⟩
    · exact Or.inl ⟨p, (dataAt_pos s j p).symm⟩
  · rintro (⟨p, rfl⟩ | ⟨p, c, hc, rfl⟩)
    · exact ⟨p, pos s j.val p, Nat.lt_succ_self _, dataAt_pos s j p⟩
    · exact ⟨p, c, Nat.lt_succ_of_lt hc, rfl⟩

end UniversalClique.PhysicalBudget
