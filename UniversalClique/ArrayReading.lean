module

public import UniversalClique.ArrayPool
public import UniversalClique.GlobalTests
public import UniversalClique.LocalExclusion

/-!
# Reordering site observations and reading the shared decoder

The positions of the tested pool and the two outside banks partition the
coordinates of a site. Reordering is invertible even for arbitrary input
vectors. The decoder undoes this reordering, after the two shared arms
have been installed, and uses the original label of the tested edge.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel

open PartitionSampling PartitionSampling.Template HistoryChain
open _root_.UniversalClique.Disjoint.Sources

variable {m R : ℕ} (hm : 2 * R ≤ m)

private theorem bank_ne (j : Context m R) (i k : Fin R) :
    bankEmb hm false j i ≠ bankEmb hm true j k := by
  apply j.2.injective.ne
  intro h
  have he := congrArg Fin.val h
  simp [bank] at he
  omega

/-- The three ordered groups of arms account for all the site indices. -/
def coordinates (j : Context m R) : (Fin (m - 2 * R) ⊕ Fin R ⊕ Fin R) ≃ Fin m :=
  Equiv.ofBijective
    (Sum.elim (slotEmb j) (Sum.elim (bankEmb hm false j) (bankEmb hm true j))) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
      rintro (i|i|i) (k|k|k) h
      · exact congrArg Sum.inl ((slotEmb j).injective h)
      · exact (slot_ne_bank hm false j i k h).elim
      · exact (slot_ne_bank hm true j i k h).elim
      · exact (slot_ne_bank hm false j k i h.symm).elim
      · exact congrArg (fun f => Sum.inr (Sum.inl f)) ((bankEmb hm false j).injective h)
      · exact (bank_ne hm j i k h).elim
      · exact (slot_ne_bank hm true j k i h.symm).elim
      · exact (bank_ne hm j k i h.symm).elim
      · exact congrArg (fun f => Sum.inr (Sum.inr f)) ((bankEmb hm true j).injective h))

theorem prod_coordinates (j : Context m R) (f : Fin m → ℝ) :
    (∏ k, f k) = (∏ i, f (slotEmb j i)) *
      ((∏ i, f (bankEmb hm false j i)) * ∏ i, f (bankEmb hm true j i)) := by
  rw [← (coordinates hm j).prod_comp f, Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

abbrev LocalSite (m R : ℕ) (V A : Type) :=
  Observed (Fin (m - 2 * R)) V A (Fin R) A

/-- Reorder the vertex and its vector of arms for one partition. -/
def recode (V A : Type) (j : Context m R) : Site m V A ≃ LocalSite m R V A where
  toFun x := ((x.1,x.2 ∘ slotEmb j),x.2 ∘ bankEmb hm false j,x.2 ∘ bankEmb hm true j)
  invFun y := (y.1.1, Sum.elim y.1.2 (Sum.elim y.2.1 y.2.2) ∘ (coordinates hm j).symm)
  left_inv x := by
    refine Prod.ext rfl ?_
    funext k
    obtain ⟨a,rfl⟩ := (coordinates hm j).surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases a with i|i|i <;> rfl
  right_inv y := by
    have hf := (coordinates hm j).symm_apply_apply
    have h₀ (i) : (coordinates hm j).symm (slotEmb j i) = Sum.inl i := hf (Sum.inl i)
    have h₁ (i) : (coordinates hm j).symm (bankEmb hm false j i) = Sum.inr (Sum.inl i) := hf (Sum.inr (Sum.inl i))
    have h₂ (i) : (coordinates hm j).symm (bankEmb hm true j i) = Sum.inr (Sum.inr i) := hf (Sum.inr (Sum.inr i))
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · funext i
      simp [h₀]
    · funext i
      simp [h₁]
    · funext i
      simp [h₂]

def reading (V A L : Type) :
    Records.Reading m R (Increment m V A L) (Site m V A) (LocalSite m R V A) where
  obs j _ := recode hm V A j ∘ Prod.fst
  recode j _ := recode hm V A j
  onto j _ x := ⟨((recode hm V A j).symm x,fun _ => none), (recode hm V A j).apply_symm_apply x⟩

variable {V A L : Type} (d : Fin m → Fin m → Site m V A → Site m V A → L → Bool)

def tests : Records.Tests m (Outcome m V A L) (Increment m V A L) L (Site m V A) where
  view i z := z.1 i
  answer i k z := d i k (z.1 i) (z.1 k) (label i k z)
  read i k z := d i k z.1.1 z.2.1.1 z.2.2

theorem correctReading : (tests d).CorrectReading (records m V A L) :=
  fun _ _ _ _ _ _ _ => rfl

theorem reading_view (s : Bool) (j : Context m R) (i : Fin (m - 2 * R)) :
    (reading hm V A L).obs j i ∘ (records m V A L).inc (selected hm s j) (site j i) =
      (reading hm V A L).recode j i ∘ (tests d).view (site j i) := rfl

def decoder : Decoder (Context m R) (Fin (m - 2 * R)) V A L (Fin R) A :=
  fun (j,i,k,z) u w =>
    d (site j i) (site j k) ((recode hm V A j).symm (CorePair.left k z,u.1,w.1))
      ((recode hm V A j).symm (CorePair.right i z,u.2,w.2)) z.2.2.1.2.2

end UniversalClique.ArrayModel
