module

public import UniversalClique.KLPacking

/-!
# The arm budget at a fixed history

Section 1, Step 2. Conditional independence under the reference law
allows us to multiply the arm likelihoods. Each conditional factor has
mean at most one, including at null vertices. The log test applied to the
whole increment then pays for all the conditional arm divergences at once.
-/

@[expose] public section

namespace UniversalClique.RelativeEntropy

open Finset
open scoped Classical

variable {Ω W V A I : Type*} [Fintype Ω] [Fintype V] [Fintype A]
variable {q p : Ω → ℝ}

namespace Endpoint

variable (i : Endpoint Ω W V A)

omit [Fintype V] [Fintype A] in
theorem cond_nonneg (hp : ∀ x, 0 ≤ p x) (z : V) (y : A) :
    0 ≤ i.cond p z y :=
  div_nonneg (marginal_nonneg hp _ _) (marginal_nonneg hp _ _)

/-- The conditional on a null vertex has total mass zero. -/
theorem cond_sum_le_one (q : Ω → ℝ) (z : V) :
    ∑ y, i.cond q z y ≤ 1 := by
  have he : ∑ y, marginal q i.va (z,y) = marginal q (i.vertex ∘ i.observe) z := by
    have h := marginal_comp q i.va Prod.fst z
    rw [Fintype.sum_prod_type, sum_comm] at h
    simp only [sum_ite_eq', mem_univ, ite_true] at h
    exact h
  simp only [cond, div_eq_mul_inv, ← sum_mul, he]
  exact div_self_le_one _

/-- The arm cost depends only on the distribution of the endpoint's
increment. Thus a bound for one-site increments applies to arms computed
using separate joint laws, provided their one-site marginals agree. -/
theorem armCost_marginal [Fintype W] (q p : Ω → ℝ) :
    i.armCost q p =
    (Endpoint.mk id i.vertex i.arm).armCost (marginal q i.observe) (marginal p i.observe) := by
  have hv (r : Ω → ℝ) :
      marginal (marginal r i.observe) i.vertex = marginal r (i.vertex ∘ i.observe) :=
    funext (marginal_comp r i.observe i.vertex)
  have ha (r : Ω → ℝ) :
      marginal (marginal r i.observe) (Endpoint.mk id i.vertex i.arm).va = marginal r i.va :=
    funext (@marginal_comp Ω W (V × A) _ _ (Classical.typeDecidableEq _) r i.observe
      (fun w => (i.vertex w, i.arm w)))
  simp only [armCost, kl, cond, Function.comp_id, hv, ha]

end Endpoint

variable [Fintype I]

/-- Test function form of independence of the whole family of outside
arms given the vertex. The increment may include further observations. -/
def ArmsGivenVertex (p : Ω → ℝ) (v : Ω → V) (a : I → Ω → A) : Prop :=
  ∀ g : I → V → A → ℝ,
    (∑ x, p x * ∏ i, g i (v x) (a i x)) =
      ∑ z, marginal p v z *
        ∏ i, ∑ y, (Endpoint.mk id v (a i)).cond p z y * g i z y

/-- Conditional product estimate with no positivity assumption on the
reference atoms. -/
theorem arm_product_le_one {v : Ω → V} {a : I → Ω → A}
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hind : ArmsGivenVertex p v a) :
    (∑ x, p x * ∏ i, (Endpoint.mk id v (a i)).armRatio q p x) ≤ 1 := by
  let e (i : I) := Endpoint.mk id v (a i)
  let g (i : I) (z : V) (y : A) := (e i).cond q z y / (e i).cond p z y
  refine (hind g).le.trans ?_
  have hg (i : I) (z : V) (y : A) : 0 ≤ g i z y :=
    div_nonneg ((e i).cond_nonneg hq z y) ((e i).cond_nonneg hp z y)
  have h (i : I) (z : V) : (∑ y, (e i).cond p z y * g i z y) ≤ 1 := by
    refine le_trans ?_ ((e i).cond_sum_le_one q z)
    apply sum_le_sum
    intro y _
    by_cases hz : (e i).cond p z y = 0
    · rw [hz, zero_mul]
      exact (e i).cond_nonneg hq z y
    · exact (mul_div_cancel₀ _ hz).le
  have hmass : ∑ z, marginal p v z * 1 = 1 := by
    simpa only [mul_one, hp1] using marginal_sum p v (fun _ => 1)
  refine le_trans ?_ hmass.le
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (marginal_nonneg hp v z)
  have hprod := prod_le_prod₀ (s := (univ : Finset I))
    (fun i _ => sum_nonneg fun y _ => mul_nonneg ((e i).cond_nonneg hp z y) (hg i z y))
    (fun i _ => h i z)
  simpa only [prod_const_one] using hprod

/-- Row estimate of Section 1, Step 2. Only the reference arms need
conditional independence. The branch law may correlate all of them. -/
theorem arm_budget {v : Ω → V} {a : I → Ω → A} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ p x) (hdom : ∀ x, 0 < q x → 0 < p x)
    (hq1 : ∑ x, q x = 1) (hp1 : ∑ x, p x = 1) (hind : ArmsGivenVertex p v a) :
    (∑ i, (Endpoint.mk id v (a i)).armCost q p) ≤ kl q p := by
  let e (i : I) := Endpoint.mk id v (a i)
  have hn (i : I) (x : Ω) : 0 ≤ (e i).armRatio q p x :=
    div_nonneg ((e i).cond_nonneg hq _ _) ((e i).cond_nonneg hp _ _)
  have hpos (i : I) (x : Ω) (hx : 0 < q x) : 0 < (e i).armRatio q p x :=
    ((e i).ratios_pos hq hp hx (hdom x hx)).2
  refine le_trans (le_of_eq ?_) (log_test_le_kl (fun x => ∏ i, (e i).armRatio q p x)
    hq hp hdom hq1 (fun x => prod_nonneg fun i _ => hn i x)
    (fun x hx => prod_pos fun i _ => hpos i x hx) (arm_product_le_one hq hp hp1 hind))
  simp_rw [Endpoint.armCost_eq _ hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rcases (hq x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [Real.log_prod (fun i _ => (hpos i x hx).ne'), mul_sum]

/-- The pair laws may have different joint distributions as the other
endpoint varies. A common increment marginal on each side suffices. -/
theorem arm_budget_marginals [Fintype W] (e : I → Endpoint Ω W V A)
    {Q P : I → Ω → ℝ} {q₀ p₀ : W → ℝ} {v : W → V}
    (hvertex : ∀ i, (e i).vertex = v)
    (hmq : ∀ i, marginal (Q i) (e i).observe = q₀)
    (hmp : ∀ i, marginal (P i) (e i).observe = p₀)
    (hq : ∀ w, 0 ≤ q₀ w) (hp : ∀ w, 0 ≤ p₀ w)
    (hdom : ∀ w, 0 < q₀ w → 0 < p₀ w) (hq1 : ∑ w, q₀ w = 1) (hp1 : ∑ w, p₀ w = 1)
    (hind : ArmsGivenVertex p₀ v (fun i => (e i).arm)) :
    (∑ i, (e i).armCost (Q i) (P i)) ≤ kl q₀ p₀ := by
  refine le_trans (le_of_eq ?_) (arm_budget hq hp hdom hq1 hp1 hind)
  apply sum_congr rfl
  intro i _
  rw [Endpoint.armCost_marginal, hmq, hmp, hvertex]

end UniversalClique.RelativeEntropy
