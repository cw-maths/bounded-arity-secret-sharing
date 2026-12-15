module

public import UniversalClique.ReadTwo

/-!
# From one-edge no-signalling to the block estimate

A projection of each independent edge draw keeps precisely what the
given block can observe. If each such projection has a law determined
by the local vertices, so does the full block observation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ReadTwo

open Finset
open scoped Classical

variable {I E A Ω V B W : Type*} [Fintype A]
variable {C : Type*} [Fintype C]

/-- Coordinatewise pushforward commutes with repeated integration. -/
theorem integrate_map (p : E → A → ℝ) (q : E → C → ℝ) (φ : E → A → C)
    (h : ∀ (e : E) (t : C → ℝ), (∑ a, p e a * t (φ e a)) = ∑ c, q e c * t c)
    (l : List E) (f : (E → C) → ℝ) (x : E → A) :
    integrate p l (fun y => f (fun e => φ e (y e))) x =
      integrate q l f (fun e => φ e (x e)) := by
  induction l generalizing f with
  | nil => rfl
  | cons e es ih =>
    rw [integrate, integrate, ← ih]
    apply congrArg (fun t => integrate p es t x)
    funext y
    rw [← h e (fun c => f (Function.update (fun d => φ d (y d)) e c))]
    refine sum_congr rfl fun a _ => ?_
    have he : (fun d => φ d (Function.update y e a d)) =
        Function.update (fun d => φ d (y d)) e (φ e a) := by
      funext d
      by_cases hd : d = e
      · subst d
        simp
      · simp [Function.update_of_ne hd]
    rw [he]

/-- For each block record the joint edge on internal edges, the near
arm on crossing edges and a constant on disjoint edges. The hypothesis
on these projections is exactly the single-edge locality needed. It
implies locality for tests of the entire block, as in productBound_two. -/
theorem locality (obs : I → Ω → W) (π : I → V → B) (k : V → E → A → ℝ)
    (l : List E) (x : E → A) (draw : V → (E → A) → Ω)
    (φ : I → E → A → C) (view : I → B → (E → C) → W)
    (q : I → B → E → C → ℝ)
    (hview : ∀ i v y, obs i (draw v y) = view i (π i v) (fun e => φ i e (y e)))
    (hedge : ∀ i v e (t : C → ℝ),
      (∑ a, k v e a * t (φ i e a)) = ∑ c, q i (π i v) e c * t c)
    (i : I) (t : W → ℝ) : ∃ h : B → ℝ, ∀ v,
      integrate (k v) l (fun y => t (obs i (draw v y))) x = h (π i v) := by
  refine ⟨fun b => integrate (q i b) l (fun y => t (view i b y))
    (fun e => φ i e (x e)), fun v => ?_⟩
  simp only [hview]
  exact integrate_map (k v) (q i (π i v)) (φ i) (hedge i v) l
    (fun y => t (view i (π i v) y)) x

/-- The normalized product inequality from the local kernel conditions.
Each edge has at most two blocks with nonconstant projections. -/
theorem productBound_of_edge_views [Fintype I] [Fintype Ω] [Fintype V]
    (p : Ω → ℝ) (obs : I → Ω → W)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (π : I → V → B)
    (k : V → E → A → ℝ) (hk : ∀ v e a, 0 ≤ k v e a)
    (hk1 : ∀ v e, ∑ a, k v e a = 1)
    (l : List E) (x : E → A) (draw : V → (E → A) → Ω)
    (hlaw : ∀ t : Ω → ℝ, (∑ ω, p ω * t ω) =
      ∑ v, w v * integrate (k v) l (fun y => t (draw v y)) x)
    (φ : I → E → A → C) (view : I → B → (E → C) → W)
    (q : I → B → E → C → ℝ)
    (hview : ∀ i v y, obs i (draw v y) = view i (π i v) (fun e => φ i e (y e)))
    (hedge : ∀ i v e (t : C → ℝ),
      (∑ a, k v e a * t (φ i e a)) = ∑ c, q i (π i v) e c * t c)
    (hread : ∀ e, ∃ s : Finset I, s.card ≤ 2 ∧ ∀ i ∉ s, ∀ a b, φ i e a = φ i e b)
    (hind : ∀ h : I → B → ℝ, (∑ v, w v * ∏ i, h i (π i v)) =
      ∏ i, ∑ v, w v * h i (π i v)) :
    RelativeEntropy.ProductBound p obs 2 := by
  refine productBound_two p obs w hw hw1 π k hk hk1 l x draw hlaw ?_
    (locality obs π k l x draw φ view q hview hedge) hind
  intro v e
  obtain ⟨s, hs, hfix⟩ := hread e
  refine ⟨s, hs, fun i hi y a => ?_⟩
  rw [hview, hview]
  apply congrArg (view i (π i v))
  funext d
  by_cases hd : d = e
  · subst d
    exact hfix i hi _ _
  · rw [Function.update_of_ne hd]

end UniversalClique.ReadTwo

end
