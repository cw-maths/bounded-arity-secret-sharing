module

public import UniversalClique.LocalPrivacy

/-!
# Singleton observations after selective repair

Pair draws, including any forced redraws, disappear from a singleton
test. The site uses only its two predictors and original history.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Selective

open Finset hiding attach
open RelativeEntropy FiniteScore ArmRepair
open scoped Classical

variable {I J X Y A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype X] [Fintype Y] [Fintype A]
    (p : I → X → ℝ) (q : I → Y → ℝ) (f : I → X → Y)
    (P : (I → X) → J → A → ℝ) (Q : (I → Y) → J → A → ℝ)
    (τ : ℝ) (force : (I → X) → (I → Y) → J → Prop)

theorem repair_site (hq : ∀ i, Law (q i)) (hQ : ∀ y j, Law (Q y j))
    (u : (J → A) × (I → X)) (i : I) (g : Y → ℝ) :
    (∑ z, repair p q f P Q τ force u z * g (z.2 i)) =
      ∑ y, redraw (p i) (q i) (f i) τ False (u.2 i) y * g y := by
  have h (y : I → Y) := layer_law (P u.2) (Q y) (fun _ => id) τ (force u.2 y) (hQ y) u.1
  rw [show (fun a b : J => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq J) from Subsingleton.elim _ _] at h
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [repair,twoStage,← sum_mul,← mul_sum,(h _).norm,mul_one]
  exact LocalDraw.coordinate (fun k => redraw (p k) (q k) (f k) τ False (u.2 k))
    (fun k => redraw_law _ _ _ _ _ (hq k) _) i g

variable {Ω W R B : Type} [Fintype Ω] [Fintype W] [Fintype R] [Fintype B]

/-- The joint law tested here is exactly the form of the native
site privacy statement. No restriction on the pair inputs is used. -/
theorem repair_private (μ ν : Ω → ℝ) (w : Ω → W) (r : Ω → I → R) (b : Ω → I → B)
    (x : Ω → I → X) (z : Ω → J → A)
    (F : I → B → X → ℝ) (D : I → W → R → Y → ℝ)
    (G : Ω → (I → X) → J → A → ℝ) (E : Ω → (I → Y) → J → A → ℝ)
    (hD : ∀ i t u, Law (D i t u)) (hE : ∀ a y j, Law (E a y j)) (i : I)
    (h : marginal μ (fun a => (w a,r a i,b a i,x a i)) =
      marginal ν (fun a => (w a,r a i,b a i,x a i))) :
    let K := fun a => repair (fun k => F k (b a k)) (fun k => D k (w a) (r a k))
      f (G a) (E a) τ force (z a,x a)
    let obs := fun u : ((J → A) × (I → Y)) × Ω => (w u.2,r u.2 i,u.1.2 i)
    marginal (attach μ K) obs = marginal (attach ν K) obs := by
  intro K obs
  let base := fun a => (w a,r a i,b a i,x a i)
  have test (ρ : Ω → ℝ) (g : W × R × Y → ℝ) :
      (∑ v, marginal (attach ρ K) obs v * g v) =
        ∑ v, marginal ρ base v *
          ∑ y, redraw (F i v.2.2.1) (D i v.1 v.2.1) (f i) τ False v.2.2.2 y * g (v.1,v.2.1,y) := by
    rw [marginal_sum,marginal_sum,Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [attach,mul_assoc,← mul_sum]
    exact congrArg (ρ a * ·) (repair_site (fun k => F k (b a k)) (fun k => D k (w a) (r a k))
      f (G a) (E a) τ force (fun k => hD k _ _) (hE a) (z a,x a) i
      (fun y => g (w a,r a i,y)))
  funext v
  have he := test μ (fun t => if t = v then 1 else 0)
  change marginal μ base = marginal ν base at h
  rw [h,← test ν (fun t => if t = v then 1 else 0)] at he
  simpa using he

end UniversalClique.Selective
