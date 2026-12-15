module

public import UniversalClique.TaggedPair

/-!
# Identifying a pair law from its two marginals and its shared edge

Project the two endpoint factors separately while retaining a test
of the pair-only label. The resulting three-factor moments determine
the entire law on the observations available to the decoder.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.TaggedPair

open RelativeEntropy
open scoped Classical

variable {Ω Ω' X Y V A L : Type} [Fintype Ω] [Fintype Ω'] [Fintype X] [Fintype Y]
  {p : Ω → ℝ} {l r : Ω → X} {label : Ω → L} {va vb : X → V × A}

theorem Side.map (s : Side p l r label va) (u v : X → Y) (a : Y → V × A)
    (h : ∀ x, a (u x) = va x) : Side p (u ∘ l) (v ∘ r) label a := by
  intro g t
  obtain ⟨M,hM⟩ := s (g ∘ v) t
  refine ⟨M,fun f => (hM (f ∘ u)).trans ?_⟩
  rw [marginal_sum, marginal_sum]
  simp only [Function.comp_apply, h]

variable [Fintype V] [Fintype A] [Fintype L]
  {w u : V → ℝ} {e : V → V → A × A × L → ℝ}

omit [Fintype X] [Fintype Y] in
theorem Edge.map (s : Edge p l r label va vb w u e) (x y : X → Y) (a b : Y → V × A)
    (hx : ∀ d, a (x d) = va d) (hy : ∀ d, b (y d) = vb d) :
    Edge p (x ∘ l) (y ∘ r) label a b w u e := by
  intro f g h
  simpa only [Function.comp_apply, hx, hy] using s f g h

omit [Fintype L] in
theorem Side.replace (s : Side p l r label va) (hp : ∀ z, 0 ≤ p z)
    (f g : X → ℝ) (h : L → ℝ) :
    (∑ z, p z * (f (l z) * g (r z) * h (label z))) =
      ∑ z, p z * (Pool.mean (marginal p l) f va (va (l z)) * g (r z) * h (label z)) := by
  obtain ⟨M,hM⟩ := s g h
  exact (hM f).trans ((Pool.isMean (marginal_nonneg hp _) f va M).trans
    (hM (fun x => Pool.mean (marginal p l) f va (va x))).symm)

theorem moment (hp : ∀ z, 0 ≤ p z) (s : Side p l r label va) (t : Side p r l label vb)
    (a : Edge p l r label va vb w u e) (f g : X → ℝ) (h : L → ℝ) :
    (∑ z, p z * (f (l z) * g (r z) * h (label z))) =
      ∑ v, ∑ y, ∑ z, w v * u y * e v y z *
        (Pool.mean (marginal p l) f va (v,z.1) *
         Pool.mean (marginal p r) g vb (y,z.2.1) * h z.2.2) := by
  refine (s.replace hp f g h).trans (Eq.trans ?_ (a (Pool.mean (marginal p l) f va)
    (Pool.mean (marginal p r) g vb) h))
  simpa only [mul_comm] using t.replace hp g (fun x => Pool.mean (marginal p l) f va (va x)) h

variable {q : Ω' → ℝ} {l' r' : Ω' → X} {label' : Ω' → L}

/-- The two underlying sample spaces may contain different redundant
coordinates. The decoder sees just two sites and the shared label. -/
theorem identify (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hl : marginal p l = marginal q l') (hr : marginal p r = marginal q r')
    (s : Side p l r label va) (t : Side p r l label vb)
    (a : Edge p l r label va vb w u e)
    (s' : Side q l' r' label' va) (t' : Side q r' l' label' vb)
    (a' : Edge q l' r' label' va vb w u e) (F : X → X → L → ℝ) :
    (∑ z, p z * F (l z) (r z) (label z)) =
      ∑ z, q z * F (l' z) (r' z) (label' z) := by
  have h : marginal p (fun z => (l z,r z,label z)) =
      marginal q (fun z => (l' z,r' z,label' z)) := by
    funext ⟨x,y,c⟩
    let f := fun a : X => if a = x then (1 : ℝ) else 0
    let g := fun b : X => if b = y then (1 : ℝ) else 0
    let k := fun d : L => if d = c then (1 : ℝ) else 0
    have h₁ := moment hp s t a f g k
    rw [hl,hr] at h₁
    have h₂ := h₁.trans (moment hq s' t' a' f g k).symm
    simp only [marginal, Prod.mk.injEq]
    simpa only [f,g,k,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
      ← ite_and, and_assoc, and_comm, and_left_comm] using h₂
  have e := congrArg (fun μ : X × X × L → ℝ => ∑ z, μ z * F z.1 z.2.1 z.2.2) h
  simpa only [marginal_sum] using e

end UniversalClique.TaggedPair
