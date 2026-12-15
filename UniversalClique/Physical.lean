module

public import UniversalClique.ConditionalTable

/-!
# A checked statement obtained directly from any bounded-cost scheme

The same lower coalition and message positions implement all cliques.
For that coalition the data-and-guard budget is an average over positions.
This does not bound the information price of a fixed message.
-/

@[expose] public section

namespace UniversalClique

open scoped ENNReal

/-- A single setup for all requested cliques and the averaged total
correlation estimate for the same lower helpers, starting with an
arbitrary countable deal. The conditional table includes the selector
and lower helpers but no guards or prefix, which the average itself adds. -/
theorem activation_and_budget {k n : ℕ} (hk : 2 ≤ k) (code : Codec k)
    (d : Deal (Participant k)) (perfect : d.Perfect (authorized code))
    (c : ℕ) (low : d.total ≤ ↑(c * blockSize k ^ 2))
    (s : Row k → Offset k) (i : Stage k) (j : Offset k) (e : Fin n ↪ Row k)
    (D : Finset (DataSite k)) (hD : ∀ p, (e p, column (s (e p)) j) ∉ D) :
    ∃ (H : Finset (Helper k)) (x y : Finset (Fin n) → Helper k)
      (hfin : BoundedArity.pmfEntropy d.canonical.μ ≠ ⊤),
      H.card + 1 = threshold i ∧ (∀ T, x T ∉ H ∧ y T ∉ H) ∧
      (readSetup d.canonical hfin (slice s i H D) (fun p => site s j (e p))
        (fun T => helper false (x T)) (fun T => helper true (y T))).Implements ∧
      PhysicalBudget.average (d.canonical.condH
        (insert (selector i) (H.image (helper false) ∪ H.image (helper true)))) ≤
          (225 / 4 : ℝ) * c * (4 * (k : ℝ)) ^ 2 := by
  have hfin := d.canonical_finite (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) low)
  obtain ⟨H, x, y, hsize, fresh, hsetup⟩ := extract_fixed_setup code hk d.canonical hfin
    (d.canonical_perfect perfect) s i j e D hD
  exact ⟨H, x, y, hfin, hsize, fresh, hsetup,
    conditional_budget d.canonical hfin _ c (by rw [d.canonical_total]; exact low)⟩

end UniversalClique
