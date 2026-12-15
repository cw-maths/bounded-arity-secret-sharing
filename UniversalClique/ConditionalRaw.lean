module

public import UniversalClique.RecordObservation
public import UniversalClique.BranchTest
public import UniversalClique.CouplingFills

/-!
# Normalized full increments from conditional records

On histories of positive branch mass we use the actual conditional
increments under both laws. Elsewhere we may choose the same normalized
law twice. A section of the observation map lifts the reference site law
to such a law, preserving the site marginal even at null histories.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint.BranchTest

open Merge RelativeEntropy HistoryChain

variable {m : ℕ} {J H I X V L Z Ω W A P : Type}
    [Fintype J] [Fintype H] [Fintype X] [Fintype Z] [Fintype Ω]
    (b : BranchTest J H I X V L Z) (r : Records m Ω H W V A P)
    (q p : Ω → ℝ) (S : J → Finset (Fin m)) (idx : J → I → Fin m)
    (o : J → I → W → X) (ho : ∀ j i, Function.Surjective (o j i))

def fromRecords : Raw J H I X W where
  q j i a := if 0 < marginal q (r.hist (S j)) a then r.one q (S j) (idx j i) a
    else marginal (b.site j i a) (Function.surjInv (ho j i))
  p j i a := if 0 < marginal q (r.hist (S j)) a then r.one p (S j) (idx j i) a
    else marginal (b.site j i a) (Function.surjInv (ho j i))
  obs j i _ := o j i

theorem fromRecords_q (j : J) (i : I) (a : H) (ha : 0 < marginal q (r.hist (S j)) a) :
    (b.fromRecords r q p S idx o ho).q j i a = r.one q (S j) (idx j i) a := by
  simp only [fromRecords, ite_eq_left ha]

theorem fromRecords_p (j : J) (i : I) (a : H) (ha : 0 < marginal q (r.hist (S j)) a) :
    (b.fromRecords r q p S idx o ho).p j i a = r.one p (S j) (idx j i) a := by
  simp only [fromRecords, ite_eq_left ha]

variable [Fintype W] [Fintype I]

private theorem lift_project (μ : X → ℝ) (g : W → X) (hg : Function.Surjective g) (x : X) :
    μ x = marginal (marginal μ (Function.surjInv hg)) g x := by
  classical
  simpa [marginal, mul_ite, Function.surjInv_eq] using
    (marginal_sum μ (Function.surjInv hg) (fun w => if g w = x then 1 else 0)).symm

theorem fromRecords_valid (hq : ∀ z, 0 ≤ q z) (hp : ∀ z, 0 ≤ p z)
    (hd : ∀ z, 0 < q z → 0 < p z) (hn : 1 < (Fintype.card I : ℝ))
    (hsite : ∀ j i a, 0 < marginal p (r.hist (S j)) a →
      marginal (r.one p (S j) (idx j i) a) (o j i) = b.site j i a) :
    Increments (b.fromRecords r q p S idx o ho) b.site := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by exact_mod_cast hn)
  have nn (j : J) (i : I) (a : H) : ∀ x, 0 ≤ b.site j i a x := by
    obtain ⟨k,hk⟩ := exists_ne i
    have hc := b.coupling j a i k hk.symm
    rw [← hc.left_marginal]
    exact marginal_nonneg hc.nonneg _
  have sum (j : J) (i : I) (a : H) :
      ∑ y, marginal (b.site j i a) (Function.surjInv (ho j i)) y = 1 := by
    simpa only [mul_one,b.site_sum] using
      marginal_sum (b.site j i a) (Function.surjInv (ho j i)) (fun _ => 1)
  have pos (j : J) (a : H) (ha : 0 < marginal q (r.hist (S j)) a) :
      0 < marginal p (r.hist (S j)) a :=
    (marginal_nonneg hp _ _).lt_of_ne fun he =>
      ha.ne' (marginal_zero_of_zero hq hp hd _ _ he.symm)
  constructor
  · intro j i a
    simp only [fromRecords]
    split
    · exact given_nn _ _ hq _
    · exact marginal_nonneg (nn _ _ _) _
  · intro j i a
    simp only [fromRecords]
    split
    · exact given_nn _ _ hp _
    · exact marginal_nonneg (nn _ _ _) _
  · intro j i a
    simp only [fromRecords]
    split
    · exact given_dom _ _ hq hp hd _
    · exact fun _ h => h
  · intro j i a
    simp only [fromRecords]
    split
    next ha => exact given_sum _ _ q a ha
    · exact sum j i a
  · intro j i a
    simp only [fromRecords]
    split
    next ha => exact given_sum _ _ p a (pos j a ha)
    · exact sum j i a
  · intro j i a x
    simp only [fromRecords]
    split
    next ha => exact congrFun (hsite j i a (pos j a ha)).symm x
    · exact lift_project _ _ (ho j i) x

end UniversalClique.Disjoint.BranchTest
