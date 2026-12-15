module

public import UniversalClique.GridView
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# Sampling physical roles for a finite grid

One injection assigns distinct physical roles to all row and column
indices. Each mark can use arbitrary background data and the tagged
physical images of its two supports. Permuting the two index families
precomposes this injection while leaving all background data fixed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset

abbrev Assignment (n D : ℕ) (P : Type) := (Index n D ⊕ Index n D) ↪ P

variable {n D : ℕ} {P W Y : Type}

def rowEmbedding (e : Assignment n D P) : Index n D ↪ P :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def colEmbedding (e : Assignment n D P) : Index n D ↪ P :=
  ⟨fun j => e (.inr j), fun _ _ h => Sum.inr.inj (e.injective h)⟩

def physical (f : Index n D ↪ P) (S : Support n D) : Finset (P × Bool) :=
  S.map (Function.Embedding.prodMap f (Function.Embedding.refl Bool))

def sampleMarks (m : W → Finset (P × Bool) → Finset (P × Bool) → Y) :
    Marks n D (W × Assignment n D P) Y :=
  fun S T z => m z.1 (physical (rowEmbedding z.2) S) (physical (colEmbedding z.2) T)

def Invariant (p : W × Assignment n D P → ℝ) : Prop :=
  ∀ (π τ : Equiv.Perm (Index n D)) (w : W) (e : Assignment n D P),
    p (w,(Equiv.sumCongr π τ).toEmbedding.trans e) = p (w,e)

theorem sample_exchangeable (p : W × Assignment n D P → ℝ) (hp : Invariant p)
    (m : W → Finset (P × Bool) → Finset (P × Bool) → Y) :
    Exchangeable p (sampleMarks m) := by
  intro π τ
  let ρ : Equiv.Perm (Assignment n D P) :=
    Equiv.embeddingCongr (Equiv.sumCongr π τ).symm (Equiv.refl _)
  refine ⟨Equiv.prodCongr (Equiv.refl _) ρ,fun z => hp π τ z.1 z.2,?_⟩
  rintro S T ⟨w,e⟩
  change m w (physical (rowEmbedding (ρ e)) S) (physical (colEmbedding (ρ e)) T) = _
  simp only [sampleMarks,physical,rename,map_map]
  rfl

theorem assignment_nonempty [Fintype P] (h : 2 * ((D+1)*n) ≤ Fintype.card P) :
    Nonempty (Assignment n D P) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_sum, Index, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, two_mul] using h

variable [Fintype P] [DecidableEq P]

def uniform (n D : ℕ) (P : Type) [Fintype P] [DecidableEq P] (q : W → ℝ)
    (z : W × Assignment n D P) : ℝ :=
  q z.1 / (Fintype.card (Assignment n D P) : ℝ)

theorem uniform_invariant (n D : ℕ) (P : Type) [Fintype P] [DecidableEq P] (q : W → ℝ) :
    Invariant (uniform n D P q) :=
  fun _ _ _ _ => rfl

theorem uniform_exchangeable (n D : ℕ) (q : W → ℝ)
    (m : W → Finset (P × Bool) → Finset (P × Bool) → Y) :
    Exchangeable (uniform n D P q) (sampleMarks m) :=
  sample_exchangeable _ (uniform_invariant _ _ _ _) _

theorem uniform_nn (q : W → ℝ) (hq : ∀ w, 0 ≤ q w) (z : W × Assignment n D P) :
    0 ≤ uniform n D P q z :=
  div_nonneg (hq _) (Nat.cast_nonneg _)

theorem uniform_sum [Fintype W] (q : W → ℝ) (hq : ∑ w, q w = 1)
    (h : 2 * ((D+1)*n) ≤ Fintype.card P) :
    ∑ z, uniform n D P q z = 1 := by
  have : Nonempty (Assignment n D P) := assignment_nonempty h
  have hc : 0 < (Fintype.card (Assignment n D P) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simpa only [uniform, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] using hq

end UniversalClique.Grid
