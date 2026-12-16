module

public import UniversalClique.HiddenTilt
public import UniversalClique.PosteriorCoarseWeight

/-!
# Reweighting the native comparison by a hidden variable

Predict one hidden score for each public decoder value. Project each
prediction against the entire native display and add the errors.
Clipping and density approximation errors are paid just once.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy MergeUpper
open scoped Classical

variable {Ω G V H : Type} [Fintype Ω] [Fintype G] [Fintype V] [Fintype H]

theorem posterior_slices (p A R q : Ω → ℝ) (g : Ω → G) (x : Ω → V) (h : Ω → H)
    (ε η : ℝ) (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z) (hr : ∀ z, 0 ≤ R z)
    (herr : (∑ z, |q z - p z * (A z * R z)|) ≤ ε)
    (hs : ∀ a : G, let s := fun z => R z * atom g a z
      tv (marginal (fun z => p z * (A z * s z)) (fun z => (x z,h z)))
        (marginal (fun z => p z * (A z * pred p s h z)) (fun z => (x z,h z))) ≤ η) :
    posteriorGap q g x h ≤ 2 * ε + 4 * (Fintype.card G : ℝ) * η := by
  let s (a : G) (z : Ω) := R z * atom g a z
  let t (z : Ω) := p z * (A z * R z)
  let y (z : Ω) := (x z,h z)
  let v (z : Ω) := (g z,y z)
  let b (z : Ω) := p z * A z
  let w (a : G) (u : H) := Pool.mean p (s a) h u
  have hw (a u) : 0 ≤ w a u := div_nonneg
    (marginal_nonneg (fun z => mul_nonneg (hp z) (mul_nonneg (hr z) (atom_bounds g a z).1)) h u)
    (marginal_nonneg hp h u)
  have ha (a : G) : (fun u => marginal t v (a,u)) =
      marginal (fun z => p z * (A z * s a z)) y := by
    funext u
    refine sum_congr rfl fun z _ => ?_
    by_cases hg : g z = a <;> simp [hg,atom,v,t,s]
  have hb (a : G) : (fun u => w a u.2 * marginal b y u) =
      marginal (fun z => p z * (A z * pred p (s a) h z)) y := by
    funext u
    rw [marginal,mul_sum,marginal]
    refine sum_congr rfl fun z _ => ?_
    by_cases hy : y z = u
    · rw [ite_eq_left hy,ite_eq_left hy,← hy]
      change pred p (s a) h z * (p z * A z) = _
      ring
    simp [hy]
  have h₁ : tv (marginal q v) (marginal t v) ≤ ε / 2 :=
    (ArmRepair.contract q t v).trans (div_le_div_of_nonneg_right herr (by norm_num))
  have h₂ : tv (marginal t v) (fun u => w u.1 u.2.2 * marginal b y u.2) ≤
      (Fintype.card G : ℝ) * η := by
    rw [tv,Fintype.sum_prod_type,sum_div,← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun a _ => ?_
    have e : tv (fun u => marginal t v (a,u)) (fun u => w a u.2 * marginal b y u) ≤ η := by
      rw [ha,hb]
      exact hs a
    exact e
  refine (posterior_weight q b g x h w (ε/2 + (Fintype.card G : ℝ) * η) hq hw
    ((ArmRepair.triangle _ (marginal t v) _).trans (add_le_add h₁ h₂))).trans_eq ?_
  ring

end UniversalClique.Replica
