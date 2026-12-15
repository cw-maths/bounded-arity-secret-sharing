module

public import UniversalClique.EdgeError

/-!
# Revealing a public projection of the edge

First predict the edge from local data. After its public projection
is revealed, update that prediction using only the local data and
the projection. The joint error grows by at most a factor of two,
even for public values of arbitrarily small probability.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω X B H : Type} [Fintype Ω] [Fintype X] [Fintype B] [Fintype H]

def update (k : X → ℝ) (g : X → B) (b : B) (x : X) : ℝ :=
  if marginal k g b = 0 then k x
  else (if g x = b then k x else 0) / marginal k g b

omit [Fintype B] in
theorem update_nn (k : X → ℝ) (g : X → B) (hk : ∀ x, 0 ≤ k x) (b : B) (x : X) :
    0 ≤ update k g b x := by
  unfold update
  split
  · exact hk x
  exact div_nonneg (by split; exact hk x; exact le_rfl) (marginal_nonneg hk g b)

omit [Fintype B] in
theorem update_sum (k : X → ℝ) (g : X → B) (hk : ∑ x, k x = 1) (b : B) :
    ∑ x, update k g b x = 1 := by
  by_cases h : marginal k g b = 0
  · simp only [update,ite_eq_left h,hk]
  simp only [update,ite_eq_right h,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ h

omit [Fintype B] in
theorem update_mass (k : X → ℝ) (g : X → B) (hk : ∀ x, 0 ≤ k x) (b : B) (x : X) :
    marginal k g b * update k g b x = if g x = b then k x else 0 := by
  by_cases h : marginal k g b = 0
  · rw [h,zero_mul]
    split
    · next he =>
        rcases (hk x).eq_or_lt with hx|hx
        · exact hx
        exact ((marginal_pos hk hx g).ne' (he.symm ▸ h)).elim
    rfl
  rw [update,ite_eq_right h,mul_div_cancel₀ _ h]

theorem attach_change (u v : H → ℝ) (k : H → X → ℝ) (hk : ∀ t x, 0 ≤ k t x)
    (hk1 : ∀ t, ∑ x, k t x = 1) : tv (attach u k) (attach v k) = tv u v := by
  rw [tv,tv,Fintype.sum_prod_type,sum_comm]
  simp only [attach,← sub_mul,abs_mul,abs_of_nonneg (hk _ _),← mul_sum,hk1,mul_one]

omit [Fintype B] in
theorem reveal_attach (w : H → ℝ) (k : H → X → ℝ) (g : X → B)
    (hk : ∀ t x, 0 ≤ k t x) :
    marginal (attach w k) (fun z => (z.1,g z.1,z.2)) =
      attach (attach w (fun t => marginal (k t) g)) (fun z => update (k z.2) g z.1) := by
  funext z
  rcases z with ⟨x,b,t⟩
  rw [marginal,Fintype.sum_prod_type]
  change _ = w t * marginal (k t) g b * update (k t) g b x
  rw [mul_assoc,update_mass _ _ (hk t)]
  by_cases h : g x = b <;> simp [attach,h,ite_and]

theorem reveal_error (p : Ω → ℝ) (x : Ω → X) (h : Ω → H)
    (k : H → X → ℝ) (g : X → B) (hk : ∀ t a, 0 ≤ k t a) (hk1 : ∀ t, ∑ a, k t a = 1) :
    err p x (fun z => (g (x z),h z)) (fun t => update (k t.2) g t.1) ≤ 2 * err p x h k := by
  let f := fun z : X × H => (z.1,g z.1,z.2)
  have he : marginal (marginal p (fun z => (x z,h z))) f =
      marginal p (fun z => (x z,g (x z),h z)) :=
    funext (@marginal_comp Ω (X × H) (X × B × H) _ _ (Classical.typeDecidableEq _) p _ f)
  have hc := contract (marginal p (fun z => (x z,h z))) (attach (marginal p h) k) f
  rw [he,show marginal (attach (marginal p h) k) f = _ from reveal_attach _ k g hk] at hc
  rw [two_mul]
  refine (triangle _ _ _).trans (add_le_add hc ?_)
  rw [attach_change _ _ (fun t : B × H => update (k t.2) g t.1) (fun t => update_nn _ _ (hk t.2) t.1)
    (fun t => update_sum _ _ (hk1 t.2) t.1)]
  have hsym (u v : B × H → ℝ) : tv u v = tv v u := by simp only [tv,abs_sub_comm]
  rw [hsym]
  exact err_project p x h k g

/-- The joint error is exactly the public average of conditional TV.
The conditional distribution on a null fibre has weight zero. -/
theorem err_average (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (k : H → X → ℝ)
    (hp : ∀ z, 0 ≤ p z) :
    err p x h k = ∑ t, marginal p h t * tv (marginal (update p h t) x) (k t) := by
  have he : marginal p (fun z => (x z,h z)) =
      ArmRepair.attach (marginal p h) (fun t => marginal (update p h t) x) := by
    funext u
    rcases u with ⟨a,t⟩
    rw [marginal,ArmRepair.attach]
    conv_rhs => arg 2; unfold marginal
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hx : x z = a
    · simp [hx,update_mass p h hp]
    simp [hx]
  rw [err,he,attach_tv _ (marginal_nonneg hp h)]

end UniversalClique.ArmRepair
