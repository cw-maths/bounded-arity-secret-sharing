module

public import UniversalClique.FinitePrediction

/-!
# Predicting a likelihood from a rounded score

Rounding the clipped likelihood changes both the score and its predictor
by at most the rounding tolerance. Only the likelihood identity on the
three observed coordinates is needed to estimate this loss.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy Finset
open scoped Classical

variable {Ω Y : Type*} [Fintype Ω]

/-- Uniform one-sided errors survive averaging over a fibre. On a null
fibre both predictors use zero. -/
theorem pred_le_add (p X W : Ω → ℝ) (h : Ω → Y) {η : ℝ} (hp : ∀ z, 0 ≤ p z)
    (hη : 0 ≤ η) (ha : ∀ z, X z ≤ W z + η) (z : Ω) :
    pred p X h z ≤ pred p W h z + η := by
  have hm : marginal (fun w => p w * X w) h (h z) ≤
      marginal (fun w => p w * W w) h (h z) + η * marginal p h (h z) := by
    unfold marginal
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    split
    · simpa only [mul_add, mul_comm η] using mul_le_mul_of_nonneg_left (ha w) (hp w)
    · simp
  unfold pred Pool.mean
  rcases (marginal_nonneg hp h (h z)).eq_or_lt with he | he
  · simp [← he, hη]
  rw [div_le_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
  exact hm

/-- A two-tolerance error suffices for the original residual even when
the prediction gain is evaluated on the rounded score. -/
theorem rounded_gain (p q ℓ X : Ω → ℝ) (h : Ω → Y) (K η : ℝ)
    (hp : ∀ z, 0 ≤ p z) (_hp1 : ∑ z, p z = 1)
    (hℓ : ∀ z, 0 ≤ ℓ z) (hℓ1 : ∑ z, p z * ℓ z = 1)
    (hK : 1 < K) (hη : 0 ≤ η) (_hX : ∀ z, 0 ≤ X z ∧ X z ≤ 1)
    (ha : ∀ z, |clip K ℓ z - X z| ≤ η)
    (hproj : ∀ f : ℝ → ℝ → Y → ℝ,
      (∑ z, q z * f (ℓ z) (X z) (h z)) = ∑ z, p z * (ℓ z * f (ℓ z) (X z) (h z))) :
    (∑ z, p z * (clip K ℓ z - pred p (clip K ℓ) h z)^2) ≤
      (∑ z, q z * (X z - pred p X h z)) + 2 * η := by
  have ht (f : ℝ → Y → ℝ) := hproj (fun l _ y => f l y)
  refine (gain p q ℓ h K hp hℓ hK.le ht).trans ?_
  have hg (z : Ω) : clip K ℓ z - pred p (clip K ℓ) h z ≤
      X z - pred p X h z + 2 * η := by
    have hx (w : Ω) : X w ≤ clip K ℓ w + η := by linarith only [(abs_le.mp (ha w)).1]
    have hb := pred_le_add p X (clip K ℓ) h hp hη hx z
    linarith only [hb, (abs_le.mp (ha z)).2]
  have hs : (∑ z, p z * (ℓ z * (clip K ℓ z - pred p (clip K ℓ) h z))) ≤
      ∑ z, p z * (ℓ z * (X z - pred p X h z + 2 * η)) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hg z) (hℓ z)) (hp z)
  refine (ht (fun x y => min 1 (x/K) - Pool.mean p (clip K ℓ) h y)).trans_le ?_
  refine hs.trans_eq ?_
  have hx := hproj (fun _ x y => x - Pool.mean p X h y)
  change _ = (∑ z, q z * (X z - Pool.mean p X h (h z))) + 2 * η
  rw [hx]
  simp only [pred, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hℓ1, one_mul]

end UniversalClique.FiniteScore
