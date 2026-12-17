module

public import UniversalClique.LocalPrivacy
public import UniversalClique.RepairProjection

/-!
# Public joint law after projecting and encoding the repaired answers

The retained observation maps to an array and a public value. The
comparison weight on the retained observation is arbitrary. Only the
actual base law is required to approximate the public array model.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.LocalDraw

open Finset hiding attach
open ArrayModel RelativeEntropy Selective FiniteScore ArmRepair MergeUpper
open scoped Classical

variable {m : ℕ} {V A L X H Y W : Type} [Fintype Y] [Fintype X] [Fintype H]
    [Fintype V] [Fintype A] [Fintype L] [Fintype W] (d : W → LocalDraw m V A L X H Y)

local notation "Raw" => Outcome m V A L
local notation "Input" => Answers m Y × Raw × W
local notation "Full" => Outcome m (V × (X → Y)) A (L × (H → Bool))

def emitPublic (u : Input) (v : W × Full) :=
  if u.2.2 = v.1 then (d u.2.2).emit (u.1,u.2.1) v.2 else 0

theorem emitPublic_law (u : Input) : Law (emitPublic d u) := by
  constructor
  · intro v
    unfold emitPublic
    split
    · exact ((d _).emit_law _).nn _
    exact le_rfl
  rw [Fintype.sum_prod_type,sum_eq_single u.2.2]
  · simpa only [emitPublic,ite_true] using ((d u.2.2).emit_law (u.1,u.2.1)).norm
  · intro w _ hw
    simp [emitPublic,Ne.symm hw]
  simp

theorem public_slice (μ : Input → ℝ) (w : W) (z : Full) :
    push (emitPublic d) μ (w,z) =
      push (d w).emit (fun u => μ (u.1,u.2,w)) z := by
  rw [push,push,Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := Answers m Y) (α₂ := Raw)]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp [emitPublic,mul_ite]

variable (b : W → Kernels m V A L) (r : W → ℝ)

def publicCoarse (v : Raw × W) := (d v.2).coarse v.1

theorem ideal :
    push (emitPublic d) (attach (attach r (fun w => (b w).law)) (publicCoarse d)) =
      fun z => r z.1 * ((d z.1).model (b z.1)).law z.2 := by
  funext z
  rcases z with ⟨w,z⟩
  rw [public_slice,← (d w).reference (b w)]
  simp only [push,attach,publicCoarse,mul_sum,mul_assoc]

theorem public_distance (μ : Input → ℝ) :
    tv (push (emitPublic d) μ) (fun z => r z.1 * ((d z.1).model (b z.1)).law z.2) ≤
      tv μ (attach (attach r (fun w => (b w).law)) (publicCoarse d)) := by
  rw [← ideal d b r]
  have he (v : Input → ℝ) : push (emitPublic d) v =
      marginal (attach v (emitPublic d)) Prod.fst := by
    funext z
    rw [marginal,Fintype.sum_prod_type,sum_eq_single z]
    · simp [push,attach]
    · intro w _ hw
      simp [hw]
    simp
  rw [he,he]
  refine (contract _ _ _).trans_eq ?_
  exact attach_change _ _ _ (fun u => (emitPublic_law d u).nn) (fun u => (emitPublic_law d u).norm)

theorem public_reference {D F : Type} [Fintype D] [Fintype F]
    (μ : D × F → ℝ) (K : F → D → Answers m Y → ℝ)
    (w : F → ℝ) (g : F → Raw × W)
    (hK : ∀ h x, Law (K h x)) {α β : ℝ}
    (h : tv (push (retain K) μ) (attach w (publicCoarse d ∘ g)) ≤ α)
    (hg : tv (marginal μ (g ∘ Prod.snd)) (attach r (fun w => (b w).law)) ≤ β) :
    tv (push (emitPublic d) (marginal (push (retain K) μ) (fun u => (u.1,g u.2))))
      (fun z => r z.1 * ((d z.1).model (b z.1)).law z.2) ≤ 2*α + β :=
  (public_distance d b r _).trans (project_repair μ K w g (publicCoarse d) _ hK
    (fun z => (d z.2).coarse_law z.1) h hg)

end UniversalClique.LocalDraw
