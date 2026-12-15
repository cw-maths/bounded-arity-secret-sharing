module

public import UniversalClique.PairLaw
public import Mathlib.Data.Fintype.BigOperators

/-!
# Extending a pair coupling by two banks of external arms

At a fixed pair of histories, attach independent draws from the two
banks at each endpoint conditional on its own vertex. The tested edge
and its two arms remain those in the core coupling. Integrating the
four fresh draws against a product test reduces it to a product test
of the core, so the same coupling identities apply.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.BankCoupling

variable {Y Z V L U W : Type}

def site (p : Y → ℝ) (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (x : Y × U × W) : ℝ := p x.1 * F (v x.1) x.2.1 * D (v x.1) x.2.2

def pair (r : Z → ℝ) (l u : Z → Y) (v v' : Y → V) (F G : V → U → ℝ)
    (D E : V → W → ℝ) (z : Z × (U × U) × (W × W)) : ℝ :=
  r z.1 * (F (v (l z.1)) z.2.1.1 * G (v' (u z.1)) z.2.1.2) *
    (D (v (l z.1)) z.2.2.1 * E (v' (u z.1)) z.2.2.2)

def left (l : Z → Y) (z : Z × (U × U) × (W × W)) : Y × U × W :=
  (l z.1, z.2.1.1, z.2.2.1)

def right (u : Z → Y) (z : Z × (U × U) × (W × W)) : Y × U × W :=
  (u z.1, z.2.1.2, z.2.2.2)

variable [Fintype U] [Fintype W]

/-- Integrate both banks of one endpoint while keeping its core fixed. -/
def average (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (f : Y × U × W → ℝ) (y : Y) : ℝ :=
  ∑ b, ∑ c, F (v y) b * D (v y) c * f (y, b, c)

theorem average_core (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (sF : ∀ t, ∑ b, F t b = 1) (sD : ∀ t, ∑ c, D t c = 1) (f : Y → ℝ) :
    average v F D (fun x => f x.1) = f := by
  funext y
  simp only [average, ← Finset.sum_mul, ← Finset.mul_sum, sD, sF, mul_one, one_mul]

theorem average_mul_core (v : Y → V) (F : V → U → ℝ) (D : V → W → ℝ)
    (f : Y × U × W → ℝ) (g : Y → ℝ) :
    average v F D (fun x => f x * g x.1) = fun y => average v F D f y * g y := by
  funext y
  simp only [average, Finset.sum_mul, mul_assoc]

theorem integrate [Fintype Y] (p : Y → ℝ) (v : Y → V) (F : V → U → ℝ)
    (D : V → W → ℝ) (f : Y × U × W → ℝ) :
    (∑ x, site p v F D x * f x) = ∑ y, p y * average v F D f y := by
  simp only [Fintype.sum_prod_type, site, average, Finset.mul_sum, mul_assoc]

/-- A product of tests on the two extended endpoints averages to the
product of their separate averages under the original pair law. -/
theorem integrate_pair [Fintype Z] (r : Z → ℝ) (l u : Z → Y) (v v' : Y → V)
    (F G : V → U → ℝ) (D E : V → W → ℝ) (f g : Y × U × W → ℝ) :
    (∑ z, pair r l u v v' F G D E z * (f (left l z) * g (right u z))) =
      ∑ z, r z * (average v F D f (l z) * average v' G E g (u z)) := by
  simp only [Fintype.sum_prod_type, pair, left, right, average, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro c' _
  ring

/-- Each bank is normalized vertex by vertex. The external kernels may
differ across the two endpoints and between the two banks. -/
theorem extend [Fintype Y] [Fintype Z] {p p' : Y → ℝ} {v v' : Y → V} {a a' : Y → L}
    {r : Z → ℝ} {l u : Z → Y} (h : PairLaw.Coupling p p' v v' a a' r l u)
    (F G : V → U → ℝ) (D E : V → W → ℝ)
    (hF : ∀ t x, 0 ≤ F t x) (hG : ∀ t x, 0 ≤ G t x)
    (hD : ∀ t x, 0 ≤ D t x) (hE : ∀ t x, 0 ≤ E t x)
    (sF : ∀ t, ∑ x, F t x = 1) (sG : ∀ t, ∑ x, G t x = 1)
    (sD : ∀ t, ∑ x, D t x = 1) (sE : ∀ t, ∑ x, E t x = 1) :
    PairLaw.Coupling (site p v F D) (site p' v' G E)
      (fun x => v x.1) (fun x => v' x.1) (fun x => a x.1) (fun x => a' x.1)
      (pair r l u v v' F G D E) (left l) (right u) := by
  have hp := integrate_pair r l u v v' F G D E
  have hl := average_core v F D sF sD
  have hr := average_core v' G E sG sE
  constructor
  · intro z
    exact mul_nonneg (mul_nonneg (h.nonneg z.1) (mul_nonneg (hF _ _) (hG _ _)))
      (mul_nonneg (hD _ _) (hE _ _))
  · intro f
    have he := hp f (fun _ => 1)
    rw [hr (fun _ => 1)] at he
    simp only [mul_one] at he
    exact he.trans ((h.left _).trans (integrate p v F D f).symm)
  · intro g
    have he := hp (fun _ => 1) g
    rw [hl (fun _ => 1)] at he
    simp only [one_mul] at he
    exact he.trans ((h.right _).trans (integrate p' v' G E g).symm)
  · intro g
    obtain ⟨m, hm⟩ := h.fillLeft (average v' G E g)
    refine ⟨m, fun f => (hp f g).trans ((hm _).trans ?_)⟩
    rw [integrate p v F D (fun x => f x * m (v x.1, a x.1)),
      average_mul_core v F D f (fun y => m (v y, a y))]
  · intro f
    obtain ⟨m, hm⟩ := h.fillRight (average v F D f)
    refine ⟨m, fun g => (hp f g).trans ((hm _).trans ?_)⟩
    rw [integrate p' v' G E (fun x => g x * m (v' x.1, a' x.1)),
      average_mul_core v' G E g (fun y => m (v' y, a' y))]
  · intro f g
    refine (hp (fun x => f (v x.1)) (fun x => g (v' x.1, a' x.1))).trans ?_
    rw [integrate p v F D (fun x => f (v x.1)),
      integrate p' v' G E (fun x => g (v' x.1, a' x.1)),
      hl (fun y => f (v y)), hr (fun y => g (v' y, a' y))]
    exact h.indepLeft f g
  · intro f g
    refine (hp (fun x => f (v x.1, a x.1)) (fun x => g (v' x.1))).trans ?_
    rw [integrate p v F D (fun x => f (v x.1, a x.1)),
      integrate p' v' G E (fun x => g (v' x.1)),
      hl (fun y => f (v y, a y)), hr (fun y => g (v' y))]
    exact h.indepRight f g

end UniversalClique.BankCoupling
