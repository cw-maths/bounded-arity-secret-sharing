module

public import UniversalClique.MergeTest

/-!
# Keeping either branch of a merged trial

Both changes of coordinates below are bijections. In each version the
context contains the tested pair, its core observation, and the history
and external arms of the branch being kept. The remaining two variables
are the other history and the arms it updates. The identities allow zero
probability on the diagonal or on any impossible observation.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.TrialSampling

open Merge

abbrev Kept (J I Z A U : Type) := (J × I × I × Z) × A × U

variable {J A B I Z U W : Type}

/-- Keep the core, first history and its external arms. -/
def keep₀ (ω : Trial J A B I (Z × U × W)) : Kept J I Z A U :=
  let ((j, a, _), i, k, z, u, _) := ω
  ((j, i, k, z), a, u)

def drop₀ (ω : Trial J A B I (Z × U × W)) : B := ω.1.2.2

def arms₀ (ω : Trial J A B I (Z × U × W)) : W := ω.2.2.2.2.2

/-- Keep the core, second history and its external arms. -/
def keep₁ (ω : Trial J A B I (Z × U × W)) : Kept J I Z B W :=
  let ((j, _, b), i, k, z, _, w) := ω
  ((j, i, k, z), b, w)

def drop₁ (ω : Trial J A B I (Z × U × W)) : A := ω.1.2.1

def arms₁ (ω : Trial J A B I (Z × U × W)) : U := ω.2.2.2.2.1

private def firstEquiv : Trial J A B I (Z × U × W) ≃ Kept J I Z A U × B × W where
  toFun ω := (keep₀ ω, drop₀ ω, arms₀ ω)
  invFun x :=
    let (((j, i, k, z), a, u), b, w) := x
    ((j, a, b), i, k, z, u, w)
  left_inv _ := rfl
  right_inv _ := rfl

private def secondEquiv : Trial J A B I (Z × U × W) ≃ Kept J I Z B W × A × U where
  toFun ω := (keep₁ ω, drop₁ ω, arms₁ ω)
  invFun x :=
    let (((j, i, k, z), b, w), a, u) := x
    ((j, a, b), i, k, z, u, w)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Mass of a context in which one history and its arm draws are retained. -/
def kept (p : J × I × I × Z → ℝ) (α : J → A → ℝ) (F : J × I × I × Z → A → U → ℝ)
    (c : Kept J I Z A U) : ℝ :=
  p c.1 * α c.1.1 c.2.1 * F c.1 c.2.1 c.2.2

variable [Fintype J] [Fintype A] [Fintype B] [Fintype I] [Fintype Z]
    [Fintype U] [Fintype W]
    (p : J × I × I × Z → ℝ) (α : J → A → ℝ) (β : J → B → ℝ)
    (F : J × I × I × Z → A → U → ℝ) (G : J × I × I × Z → B → W → ℝ)
    (law : Trial J A B I (Z × U × W) → ℝ)
    (h : ∀ j a b i k z u w, law ((j,a,b),i,k,z,u,w) =
      p (j,i,k,z) * (α j a * β j b) * (F (j,i,k,z) a u * G (j,i,k,z) b w))

include h in
theorem first (t : Kept J I Z A U → B → W → ℝ) :
    (∑ ω, law ω * t (keep₀ ω) (drop₀ ω) (arms₀ ω)) =
      ∑ c, kept p α F c * ∑ b, β c.1.1 b * ∑ w, G c.1 b w * t c b w := by
  let f := fun x : Kept J I Z A U × B × W =>
    kept p α F x.1 * (β x.1.1.1 x.2.1 * (G x.1.1 x.2.1 x.2.2 * t x.1 x.2.1 x.2.2))
  refine Eq.trans (Fintype.sum_equiv firstEquiv _ f ?_) ?_
  · rintro ⟨⟨j,a,b⟩,i,k,z,u,w⟩
    rw [h]
    simp only [f, firstEquiv, Equiv.coe_fn_mk, keep₀, drop₀, arms₀, kept]
    ring
  · simp only [Fintype.sum_prod_type, f, Finset.mul_sum]

include h in
theorem second (t : Kept J I Z B W → A → U → ℝ) :
    (∑ ω, law ω * t (keep₁ ω) (drop₁ ω) (arms₁ ω)) =
      ∑ c, kept p β G c * ∑ a, α c.1.1 a * ∑ u, F c.1 a u * t c a u := by
  let f := fun x : Kept J I Z B W × A × U =>
    kept p β G x.1 * (α x.1.1.1 x.2.1 * (F x.1.1 x.2.1 x.2.2 * t x.1 x.2.1 x.2.2))
  refine Eq.trans (Fintype.sum_equiv secondEquiv _ f ?_) ?_
  · rintro ⟨⟨j,a,b⟩,i,k,z,u,w⟩
    rw [h]
    simp only [f, secondEquiv, Equiv.coe_fn_mk, keep₁, drop₁, arms₁, kept]
    ring
  · simp only [Fintype.sum_prod_type, f, Finset.mul_sum]

/-- Marginalizing the discarded branch preserves the total probability. -/
theorem norm (hβ : ∀ j, ∑ b, β j b = 1) (hG : ∀ c b, ∑ w, G c b w = 1)
    (h : (∑ c, kept p α F c * ∑ b, β c.1.1 b * ∑ w, G c.1 b w * 1) = 1) :
    ∑ c, kept p α F c = 1 := by
  simpa only [mul_one, hG, hβ] using h

/-- If the conditional cost of the discarded columns only uses the core,
integrating out the retained history and its arms leaves the core mean. -/
theorem kept_marginal (hα : ∀ j, ∑ a, α j a = 1) (hF : ∀ c a, ∑ u, F c a u = 1)
    (g : J × I × I × Z → ℝ) :
    (∑ c, kept p α F c * g c.1) = ∑ d, p d * g d := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type]
  simp only [kept, ← Finset.sum_mul, ← Finset.mul_sum, hF, mul_one, hα]

end UniversalClique.TrialSampling
