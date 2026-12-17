module

public import UniversalClique.DecoderTransport

/-!
# Projecting decoder repair to an approximate model of the base

The comparison before projection may have a resampled base marginal.
Bound its discrepancy by forgetting the answers in the repair estimate.
The same bound pays for moving back to the true base before projection.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Selective

open Finset hiding attach
open RelativeEntropy ArmRepair MergeUpper FiniteScore
open scoped Classical

variable {X Y H Z : Type} [Fintype X] [Fintype Y] [Fintype H] [Fintype Z]

theorem retain_base (μ : X × H → ℝ) (K : H → X → Y → ℝ) (hK : ∀ h x, Law (K h x)) :
    marginal (push (retain K) μ) Prod.snd = marginal μ Prod.snd := by
  funext h
  simp only [marginal,Fintype.sum_prod_type,push,retain,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum,(hK _ _).norm,mul_one]

theorem attach_base (w : H → ℝ) (Q : H → Y → ℝ) (hQ : ∀ h, Law (Q h)) :
    marginal (attach w Q) Prod.snd = w := by
  funext h
  simp [marginal,attach,Fintype.sum_prod_type,← mul_sum,(hQ h).norm]

omit [Fintype Z] in
theorem project_base (w : H → ℝ) (g : H → Z) (Q : Z → Y → ℝ) :
    marginal (attach w (Q ∘ g)) (fun u => (u.1,g u.2)) = attach (marginal w g) Q := by
  funext z
  rcases z with ⟨y,b⟩
  rw [marginal,Fintype.sum_prod_type,sum_eq_single y]
  · rw [attach,marginal,sum_mul]
    exact sum_congr rfl fun h _ => by
      by_cases e : g h = b <;> simp [attach,e]
  · intro u _ hu
    simp [hu]
  simp

theorem project_repair (μ : X × H → ℝ) (K : H → X → Y → ℝ)
    (w : H → ℝ) (g : H → Z) (Q : Z → Y → ℝ) (r : Z → ℝ)
    (hK : ∀ h x, Law (K h x)) (hQ : ∀ z, Law (Q z)) {α β : ℝ}
    (h : tv (push (retain K) μ) (attach w (Q ∘ g)) ≤ α)
    (hg : tv (marginal μ (g ∘ Prod.snd)) r ≤ β) :
    tv (marginal (push (retain K) μ) (fun u => (u.1,g u.2))) (attach r Q) ≤ 2*α + β := by
  have hw := (contract _ _ Prod.snd).trans h
  rw [retain_base μ K hK,attach_base w (Q ∘ g) (fun h => hQ (g h))] at hw
  have hbase := (contract _ _ g).trans hw
  rw [show marginal (marginal μ Prod.snd) g = marginal μ (g ∘ Prod.snd) from
    funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) μ Prod.snd g)] at hbase
  have hsym (u v : Z → ℝ) : tv u v = tv v u := by simp only [tv,abs_sub_comm]
  rw [hsym] at hbase
  have hr := (triangle _ _ _).trans (add_le_add hbase hg)
  have hy := (contract _ _ (fun u => (u.1,g u.2))).trans h
  rw [project_base] at hy
  rw [two_mul,add_assoc]
  refine (triangle _ _ _).trans (add_le_add hy ?_)
  rw [attach_change _ _ _ (fun z => (hQ z).nn) (fun z => (hQ z).norm)]
  exact hr

end UniversalClique.Selective
