module

public import UniversalClique.LabelProjection

/-!
# Screening an observed decoder event

The two endpoint fillings may depend on a common edge draw. If one
filling uses only its own exposed coordinates, the opposite test and
any test of the shared label have a conditional mean on those
coordinates. Expanding the decoder event then allows the history labels
on this side to be forgotten.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

open Finset
open scoped Classical

variable {Ω W W' X P V E : Type*} [Fintype Ω] [Fintype W]

/-- Reduce tests against a joint draw to tests on the exposed
coordinates of one side. Only the supported edge draws matter. -/
theorem mean_of_side [Fintype E] [Fintype V]
    (p : Ω → ℝ) (l : Ω → W) (y : Ω → ℝ) (μ : E → ℝ)
    (U : E → V) (v : W → V) (α : (W → ℝ) → E → ℝ) (H : E → ℝ)
    (hn : ∀ e, 0 ≤ μ e)
    (hg : ∀ f, (∑ z, p z * (f (l z) * y z)) = ∑ e, μ e * (α f e * H e))
    (hp : ∀ f, (∑ z, p z * f (l z)) = ∑ e, μ e * α f e)
    (hα : ∀ f e (M : V → ℝ), μ e ≠ 0 → α (fun w => f w * M (v w)) e = α f e * M (U e))
    (hU : ∀ f e d, μ e ≠ 0 → μ d ≠ 0 → U e = U d → α f e = α f d) :
    ∃ M : V → ℝ, ∀ f : W → ℝ, (∑ z, p z * (f (l z) * y z)) =
      ∑ w, marginal p l w * (f w * M (v w)) := by
  let M := Pool.mean μ H U
  refine ⟨M, fun f => ?_⟩
  let a := fun u => if h : ∃ e, μ e ≠ 0 ∧ U e = u then α f h.choose else 0
  have ha (e) (he : μ e ≠ 0) : a (U e) = α f e := by
    have h : ∃ d, μ d ≠ 0 ∧ U d = U e := ⟨e, he, rfl⟩
    simp only [a, dite_eq_left h]
    exact hU f _ e h.choose_spec.1 he h.choose_spec.2
  rw [hg f, marginal_sum p l (fun w => f w * M (v w)), hp (fun w => f w * M (v w))]
  calc
    _ = ∑ e, μ e * (H e * a (U e)) := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : μ e = 0
      · simp [he]
      rw [ha e he, mul_comm (H e)]
    _ = ∑ e, μ e * (M (U e) * a (U e)) := Pool.isMean hn H U a
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : μ e = 0
      · simp [he]
      rw [hα f e M he, ha e he, mul_comm (M (U e))]

private theorem reorder [Fintype X] [Fintype P] {Y : Type*} [Fintype Y] (T : X → P → Y → ℝ) :
      (∑ x, ∑ a, ∑ z, T x a z) = ∑ z, ∑ x, ∑ a, T x a z := by
    rw [sum_comm (s := (univ : Finset Y))]
    exact sum_congr rfl fun _ _ => sum_comm

/-- A decoder may use the own observed site, the entire opposite
increment and the pair label. Its failure event preserves screening
by the own observed site. -/
theorem screens_of_label [Fintype X] [Fintype P]
    (p : Ω → ℝ) (B : Finset Ω) (l : Ω → W) (r : Ω → W') (label : Ω → P)
    (u : W → X) (va : X → V) (event : X → W' → P → Prop)
    (hB : ∀ z, z ∈ B ↔ event (u (l z)) (r z) (label z))
    (h : ∀ (g : W' → ℝ) (t : P → ℝ), ∃ M : V → ℝ, ∀ f : W → ℝ,
      (∑ z, p z * (f (l z) * g (r z) * t (label z))) =
        ∑ w, marginal p l w * (f w * M (va (u w)))) :
    Screens p B l r u := by
  intro g
  let b := fun (x : X) (a : P) (y : W') => if event x y a then g y else 0
  let δ := fun (a t : P) => if t = a then (1 : ℝ) else 0
  choose M hM using fun x a => h (b x a) (δ a)
  refine ⟨fun x => ∑ a, M x a (va x), fun f => ?_⟩
  let F := fun x w => if u w = x then f w else 0
  have hsum := congrArg (fun T : X → P → ℝ => ∑ x, ∑ a, T x a)
    (funext fun x => funext fun a => hM x a (F x))
  conv_lhs at hsum => rw [reorder]
  conv_rhs at hsum => rw [reorder]
  refine Eq.trans ?_ (hsum.trans ?_)
  · rw [← univ_inter B, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single (u (l z))]
    · simp [F, b, δ, mul_ite, hB]
    · intro x _ hx
      simp [F, hx.symm]
    · simp
  · refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    simp [F, ite_mul, mul_ite, mul_sum]

end UniversalClique.RelativeEntropy
