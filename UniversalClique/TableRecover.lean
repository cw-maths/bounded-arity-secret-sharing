module

public import UniversalClique.TableInverse
public import UniversalClique.TableRecords

/-!
# Recovering a short replica panel from larger array marks

The ordinary roles of the short experiment must have accessible slots.
One may restrict the rounding and select a subset of synthetic addresses.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica
open scoped Classical

variable {n d k u t L R : ℕ} {P E B X Y Z : Type} [Fintype X]
    (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) (hu : u ≤ t)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Y) (π : Y → Z)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (T : Finset (Role n d))

def At (k : ℕ) (e : Layout n d R P E) (x : Fin n) (i : Slots 1 R) : Prop :=
  ∀ q : Selection P E k R, restrictSample e q (.inl x) = q.1 (.inl (q.2 i))

def active (x : Fin n) : Bool := decide (Sum.inl x ∈ T)

local notation "M" => multiMarks ι hu v p r P
local notation "short" => panel (t := t) e b (v.mixMark p b U (π ∘ r)) T L

theorem recover (hU : 2 ≤ U.card) (hL : L ≤ u) (hT : T ⊆ FiniteScore.native d U)
    (hz : ∀ (q : Selection P E k R) z, restrictSample e q (.inr z) = q.1 (.inr (ι (σ z))))
    {w w' : Experiment k t R X P E × X}
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ i j, At k e x i ∧ At k e y j ∧
      M w.1.1 (w.1.2 i) (w.1.2 j) (active T x) (active T y) =
        M w'.1.1 (w'.1.2 i) (w'.1.2 j) (active T x) (active T y)) :
    short w = short w' := by
  refine (display_eq _).mpr fun f a ha => ?_
  by_cases hv : ∃ S, Visible U d S ∧ S.map b = domain a
  · have hzero (z) (he : a (b z) = some none) : z ∈ T :=
      (mem_map' b).mp (ha.2 ((mem_zeros _).mpr he))
    have hs (z) : a (b (.inr z)) ≠ some none := by
      intro he
      obtain ⟨i,_,hi⟩ := mem_map.mp (hT (hzero _ he))
      cases hi
    obtain ⟨x,hx,y,hy,hxy,A,i,j,γ,had⟩ := represent b U a hu hL ha.1 hU (active T)
      (fun z h => decide_eq_true (hzero _ h)) hs hv
    obtain ⟨s₁,s₂,h₁,h₂,he⟩ := h x hx y hy hxy
    have entry (z : Experiment k t R X P E × X) :
        Replica.read (fun _ => v.mixMark p b U (π ∘ r)) f a
          (embedChannel e b (ordinaryOrder t) z) =
        some (restrictMark σ (le_refl u) π
          (M z.1.1 (z.1.2 s₁) (z.1.2 s₂) (active T x) (active T y)) γ A i j) := by
      let q : Selection P E k R := (z.1.1.1,z.1.2)
      have ht := read_entry (Function.Embedding.refl _) (σ.trans ι) hu e b q z.1.1.2 z.2 γ
        x y (q.2 s₁) (q.2 s₂) (h₁ q) (h₂ q) (hz q) v p (π ∘ r) hx hy
        (active T x) (active T y) A i j
      rw [ite_eq_right hxy,had] at ht
      unfold multiMarks
      rw [multiTable_project]
      exact ht
    rw [entry,entry,he]
  exact (missing b U a v p (π ∘ r) hv _ f).trans (missing b U a v p (π ∘ r) hv _ f).symm

end UniversalClique.Native.Table
