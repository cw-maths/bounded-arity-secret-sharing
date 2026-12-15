module

public import UniversalClique.ExtraLabels
public import UniversalClique.PairLaw

/-!
# Coupling after attaching private labels

An endpoint may receive an extra label sampled from its entire site
record. Once both site records are fixed, the label draws are independent.
Averaging over these draws before applying the site coupling preserves
the two filling identities and the no-signalling tests.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ExtraLabels

variable {X V A D Ω : Type*} [Fintype D]

private theorem average_site (q : X → D → ℝ) (hs : ∀ x, ∑ d, q x d = 1)
    (f : X → ℝ) : average q (fun x => f x.1) = f := by
  funext x
  simp only [average, ← Finset.sum_mul, hs, one_mul]

private theorem average_factor (q : X → D → ℝ) (f : X × D → ℝ) (g : X → ℝ) :
    average q (fun x => f x * g x.1) = fun x => average q f x * g x := by
  funext x
  simp only [average, Finset.sum_mul, mul_assoc]

private theorem average_sum [Fintype X] (p : X → ℝ) (q : X → D → ℝ) (f : X × D → ℝ) :
    (∑ x : X × D, p x.1 * q x.1 x.2 * f x) = ∑ x, p x * average q f x := by
  simp only [Fintype.sum_prod_type, average, Finset.mul_sum, mul_assoc]

/-- Independent label draws preserve the coupling, even if the law of
each label depends on all the arms at that site. -/
theorem coupling [Fintype X] [Fintype Ω] {p p' : X → ℝ} {v w : X → V} {a b : X → A}
    {r : Ω → ℝ} {l u : Ω → X} {q q' : X → D → ℝ}
    (h : PairLaw.Coupling p p' v w a b r l u)
    (hq : ∀ x d, 0 ≤ q x d) (hq' : ∀ x d, 0 ≤ q' x d)
    (hs : ∀ x, ∑ d, q x d = 1) (hs' : ∀ x, ∑ d, q' x d = 1) :
    PairLaw.Coupling (fun x : X × D => p x.1 * q x.1 x.2)
      (fun x : X × D => p' x.1 * q' x.1 x.2)
      (v ∘ Prod.fst) (w ∘ Prod.fst) (a ∘ Prod.fst) (b ∘ Prod.fst)
      (law r l u q q') (left l) (right u) := by
  have hp := product_full r l u q q'
  have hl := average_site q hs
  have hr := average_site q' hs'
  constructor
  · intro z
    exact mul_nonneg (mul_nonneg (h.nonneg z.1) (hq _ _)) (hq' _ _)
  · intro f
    have he := hp f (fun _ => 1)
    rw [hr (fun _ => 1)] at he
    simp only [mul_one] at he
    exact he.trans ((h.left _).trans (average_sum p q f).symm)
  · intro g
    have he := hp (fun _ => 1) g
    rw [hl (fun _ => 1)] at he
    simp only [one_mul] at he
    exact he.trans ((h.right _).trans (average_sum p' q' g).symm)
  · intro g
    obtain ⟨m, hm⟩ := h.fillLeft (average q' g)
    refine ⟨m, fun f => (hp f g).trans ((hm _).trans ?_)⟩
    simp only [Function.comp_apply]
    rw [average_sum p q (fun x => f x * m (v x.1, a x.1)),
      average_factor q f (fun y => m (v y, a y))]
  · intro f
    obtain ⟨m, hm⟩ := h.fillRight (average q f)
    refine ⟨m, fun g => (hp f g).trans ((hm _).trans ?_)⟩
    simp only [Function.comp_apply]
    rw [average_sum p' q' (fun x => g x * m (w x.1, b x.1)),
      average_factor q' g (fun y => m (w y, b y))]
  · intro f g
    refine (hp (fun x => f (v x.1)) (fun y => g (w y.1, b y.1))).trans ?_
    simp only [Function.comp_apply]
    rw [average_sum p q (fun x => f (v x.1)),
      average_sum p' q' (fun y => g (w y.1, b y.1)),
      hl (fun x => f (v x)), hr (fun y => g (w y, b y))]
    exact h.indepLeft f g
  · intro f g
    refine (hp (fun x => f (v x.1, a x.1)) (fun y => g (w y.1))).trans ?_
    simp only [Function.comp_apply]
    rw [average_sum p q (fun x => f (v x.1, a x.1)),
      average_sum p' q' (fun y => g (w y.1)),
      hl (fun x => f (v x, a x)), hr (fun y => g (w y))]
    exact h.indepRight f g

end UniversalClique.ExtraLabels
