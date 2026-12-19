module

public import BoundedArity.InformationInequalities
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Local rank tables under restriction of scalars

A model over a finite extension can be read over its base field. Every joint
dimension is then multiplied by the same positive extension degree.
-/

@[expose] public section

namespace BoundedArity

/-- Scalar restriction commutes with a join taken over any coalition. -/
theorem jointSubspace_restrictScalars {K L V E : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V]
    [Module K V] [Module L V] [IsScalarTower K L V]
    (W : E → Submodule L V) (I : Finset E) :
    (jointSubspace W I).restrictScalars K =
      jointSubspace (fun i => (W i).restrictScalars K) I := by
  simp only [jointSubspace, Submodule.restrictScalars_iSup]

/-- Restricting scalars multiplies all local ranks by the extension degree. -/
theorem LinearRankRealizes.restrictScalars {K L E : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {g : Finset E → ℕ} (hg : LinearRankRealizes L g) :
    LinearRankRealizes K (fun I => Module.finrank K L * g I) := by
  obtain ⟨n, W, hW⟩ := hg
  apply linearRankRealizes_of_finiteDimensional (fun i => (W i).restrictScalars K)
  intro I
  rw [← jointSubspace_restrictScalars]
  calc
    Module.finrank K L * g I =
        Module.finrank K L * Module.finrank L (jointSubspace W I) := by rw [hW I]; rfl
    _ = Module.finrank K L * Module.finrank L ((jointSubspace W I).restrictScalars K) := by
      rw [(Submodule.restrictScalarsEquiv K L (Fin n → L) (jointSubspace W I)).finrank_eq]
    _ = _ := Module.finrank_mul_finrank K L ((jointSubspace W I).restrictScalars K)

/-- Any rank inequality valid over the base field therefore holds on every
rank table represented over a finite extension. -/
theorem ValidRank.apply_extension {K L E : Type*} [Fintype E]
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {a : Finset E → ℝ} (ha : ValidRank K a)
    {g : Finset E → ℕ} (hg : LinearRankRealizes L g) :
    0 ≤ inequalityValue a (fun I => (g I : ℝ)) := by
  have h := ha _ (hg.restrictScalars (K := K))
  rw [inequalityValue_nat_mul] at h
  have hd : 0 < (Module.finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (mul_nonneg_iff_of_pos_left hd).mp h

/-- Uniform representability over all sufficiently large finite fields yields
a positive multiple of the rank table over any prescribed finite field.
The explicit scale is the chosen extension degree `m + 1`. -/
theorem linearRankRealizes_mul_of_large_finite_fields {K E : Type*}
    [Field K] [Finite K] (m : ℕ) (g : Finset E → ℕ)
    (hlarge : ∀ (L : Type) [Field L] [Finite L], (m : ℕ∞) < ENat.card L →
      LinearRankRealizes L g) :
    LinearRankRealizes K (fun I => (m + 1) * g I) := by
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let L := FiniteField.Extension K (ringChar K) (m + 1)
  have hsize : (m : ℕ∞) < ENat.card L := by
    rw [ENat.card_eq_coe_natCard]
    change (m : ℕ∞) < (Nat.card (FiniteField.Extension K (ringChar K) (m + 1)) : ℕ∞)
    rw [FiniteField.natCard_extension]
    exact_mod_cast (lt_trans (Nat.lt_succ_self m)
      (Nat.lt_pow_self (n := m + 1) (Finite.one_lt_card : 1 < Nat.card K)))
  have h := (hlarge L hsize).restrictScalars (K := K)
  simpa only [L, FiniteField.finrank_extension] using h

end BoundedArity
