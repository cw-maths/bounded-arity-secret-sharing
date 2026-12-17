module

public import UniversalClique.LocalReference
public import UniversalClique.OutsideChannel

/-!
# A single channel for both branches and the split reference

Postprocessing keeps the target and outsider sets and their sampling
weights fixed. Repair uses the retained data, then a projection selects
the native array and the public value used for the private tables.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset hiding attach
open ArrayModel RelativeEntropy Selective FiniteScore ArmRepair MergeUpper
open scoped Classical

namespace OutsideChannel

variable {k m : ℕ} {X J Ω Z : Type} [Fintype J] [Fintype Ω] [Fintype Z]
    (a : OutsideChannel k m X J Ω) (K : Ω → Z → ℝ) (hK : ∀ y, Law (K y))

def post : OutsideChannel k m X J Z where
  w := a.w
  T := a.T
  B := a.B
  K j x := push K (a.K j x)
  nn := a.nn
  norm := a.norm
  size := a.size
  disj := a.disj
  knn j x := push_nn _ _ (fun y => (hK y).nn) (a.knn j x)
  knorm j x := push_sum _ _ (fun y => (hK y).norm) (a.knorm j x)

variable [Fintype X] (v : FiniteSetup k X)

omit [Fintype Z] in
private theorem post_mix (p : ∀ j, FiniteSetup.Triple (a.T j) (a.B j) X → ℝ) :
    mix a.w (fun j x => push K (a.K j x)) p = push K (mix a.w a.K p) := by
  funext z
  simp only [mix,push,sum_mul,mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

theorem post_ref : (a.post K hK).refLaw v = push K (a.refLaw v) :=
  a.post_mix K (fun j => v.comparison (a.T j) (a.B j))

theorem post_law (s : Bool) : (a.post K hK).law v s = push K (a.law v s) :=
  a.post_mix K (fun j => v.actual (a.T j) (a.B j) s)

end OutsideChannel

namespace LocalDraw

variable {k m : ℕ} {V A L X H Y W D F Ω J U : Type} [Fintype Y] [Fintype X] [Fintype H]
    [Fintype V] [Fintype A] [Fintype L] [Fintype W] [Fintype D] [Fintype F] [Fintype Ω]
    (d : W → LocalDraw m V A L X H Y)
    (o : Ω → D × F) (g : F → Outcome m V A L × W)
    (K : F → D → Answers m Y → ℝ) (hK : ∀ h x, Law (K h x))

def release (a : Ω) :=
  push (fun u => emitPublic d (u,g (o a).2)) (K (o a).2 (o a).1)

omit [Fintype Ω] [Fintype D] [Fintype F] in
include hK in
theorem release_law (a : Ω) : Law (release d o g K a) :=
  ⟨push_nn _ _ (fun _ => (emitPublic_law d _).nn) ((hK _ _).nn),
    push_sum _ _ (fun _ => (emitPublic_law d _).norm) ((hK _ _).norm)⟩

theorem release_eq (μ : Ω → ℝ) :
    push (release d o g K) μ =
    push (emitPublic d)
      (marginal (push (retain K) (marginal μ o)) (fun u => (u.1,g u.2))) := by
  funext z
  conv_rhs =>
    rw [push,marginal_sum _ _ (fun u => emitPublic d u z),push_test,marginal_sum]
  rw [push]
  refine sum_congr rfl fun a _ => congrArg (μ a * ·) ?_
  rw [Fintype.sum_prod_type]
  simp [release,push,retain,ite_mul]

omit [Fintype D] [Fintype F] in
/-- Equivalent sampling order for the actual branches, keeping the
physical draw until after repair. -/
theorem release_actual (μ : Ω → ℝ) :
    push (release d o g K) μ = push (emitPublic d)
      (marginal (attach μ (fun a => K (o a).2 (o a).1)) (fun u => (u.1,g (o u.2).2))) := by
  funext z
  conv_rhs => rw [push,marginal_sum _ _ (fun u => emitPublic d u z),Fintype.sum_prod_type,sum_comm]
  rw [push]
  simp only [release,push,attach,mul_sum,mul_assoc]

variable [Fintype J] [Fintype U] (a : OutsideChannel k m U J Ω) (v : FiniteSetup k U)

theorem channel_distance (b : W → Kernels m V A L) (r : W → ℝ) (w : F → ℝ) {α β : ℝ}
    (h : tv (push (retain K) (marginal (a.refLaw v) o)) (attach w (publicCoarse d ∘ g)) ≤ α)
    (hg : tv (marginal (a.refLaw v) (fun x => g (o x).2)) (attach r (fun t => (b t).law)) ≤ β) :
    tv ((a.post (release d o g K) (release_law d o g K hK)).refLaw v)
      (fun z => r z.1 * ((d z.1).model (b z.1)).law z.2) ≤ 2*α + β := by
  rw [OutsideChannel.post_ref,release_eq]
  refine public_reference d b r _ K w g hK h ?_
  have eq : marginal (marginal (a.refLaw v) o) (g ∘ Prod.snd) =
      marginal (a.refLaw v) (fun x => g (o x).2) :=
    funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) _ o (g ∘ Prod.snd))
  rw [eq]
  exact hg

end LocalDraw
end UniversalClique
