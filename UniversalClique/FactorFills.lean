module

public import UniversalClique.Comparison

/-!
# Identifying conditional fillings from factored tests

Suppose a pair law first exposes a common record and then integrates the
two increments separately. If each conditional test depends only on the
vertex and shared arm of its own endpoint, its value agrees on support
with the corresponding conditional mean. The exposed record may include
additional coordinates invisible to either endpoint.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.RelativeEntropy

open Finset
open scoped Classical

variable {Ω T W W' V V' A A' : Type*} [Fintype Ω] [Fintype T] [Fintype W]
  (i : Endpoint Ω W V A) (j : Endpoint Ω W' V' A')
  {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z)
  (t : T → ℝ) (left : T → V × A) (right : T → V' × A')
  (α : T → (W → ℝ) → ℝ) (β : T → (W' → ℝ) → ℝ)
  (fact : ∀ f g, (∑ z, p z * (f (i.observe z) * g (j.observe z))) =
    ∑ z, t z * (α z f * β z g))
  (αone : ∀ z, t z ≠ 0 → α z (fun _ => 1) = 1)
  (βone : ∀ z, t z ≠ 0 → β z (fun _ => 1) = 1)
  (αmul : ∀ (z : T) (f : W → ℝ) (h : V × A → ℝ),
    α z (fun x => f x * h (i.vertex x,i.arm x)) = α z f * h (left z))
  (βmul : ∀ (z : T) (g : W' → ℝ) (h : V' × A' → ℝ),
    β z (fun x => g x * h (j.vertex x,j.arm x)) = β z g * h (right z))
  (αloc : ∀ f, ∃ M : V × A → ℝ, ∀ z, t z ≠ 0 → α z f = M (left z))
  (βloc : ∀ g, ∃ M : V' × A' → ℝ, ∀ z, t z ≠ 0 → β z g = M (right z))

include hp fact αone αmul αloc

omit fact in
private theorem identify_side (hf : ∀ f g, (∑ z, p z * (f (i.observe z) * g (j.observe z))) =
    ∑ z, t z * (α z f * β z g)) (f : W → ℝ) :
    ∃ F : W → ℝ, (∀ z, 0 < p z → F (i.observe z) = i.fillAvg p f z) ∧
      ∀ z, t z ≠ 0 → α z f = α z F := by
  obtain ⟨M,hM⟩ := αloc f
  let F := fun x => M (i.vertex x,i.arm x)
  have hF (z : T) (hz : t z ≠ 0) : α z f = α z F := by
    simpa only [F, one_mul, αone z hz, hM z hz] using
      (αmul z (fun _ => 1) M).symm
  refine ⟨F, ?_, hF⟩
  have htest (h : V × A → ℝ) :
      (∑ z, p z * (f (i.observe z) * h (i.va z))) =
        ∑ z, p z * (F (i.observe z) * h (i.va z)) := by
    have eq (u : W → ℝ) := hf (fun x => u x * h (i.vertex x,i.arm x)) (fun _ => 1)
    simp only [mul_one, αmul] at eq
    unfold Endpoint.va
    rw [eq f, eq F]
    apply sum_congr rfl
    intro z _
    by_cases hz : t z = 0
    · simp [hz]
    · rw [hF z hz]
  intro x hx
  have hf := htest (fun a => if a = i.va x then 1 else 0)
  have hl := marginal_sum p i.observe
    (fun w => if (i.vertex w,i.arm w) = i.va x then f w else 0)
  simp only [mul_ite, mul_one, mul_zero] at hf hl
  unfold Endpoint.fillAvg
  rw [hl, eq_div_iff (marginal_pos hp hx i.va).ne', marginal, mul_sum]
  refine Eq.trans ?_ hf.symm
  refine sum_congr rfl fun z _ => ?_
  by_cases he : i.va z = i.va x
  · simp only [ite_eq_left he]
    change M (i.va x) * p z = p z * M (i.va z)
    rw [he, mul_comm]
  · simp [he]

include βone βmul βloc

/-- A test-function factorization with local conditional means implies
the separate filling identity of the likelihood comparison. -/
theorem fillings_of_factor [Fintype W'] : SeparateFillings i j p := by
  intro f g
  obtain ⟨F,hF,eF⟩ := identify_side i j hp t left α β αone αmul αloc fact f
  have fact' (g : W' → ℝ) (f : W → ℝ) :
      (∑ z, p z * (g (j.observe z) * f (i.observe z))) =
        ∑ z, t z * (β z g * α z f) := by
    simpa only [mul_comm] using fact f g
  obtain ⟨G,hG,eG⟩ := identify_side j i hp t right β α βone βmul βloc fact' g
  rw [fact f g]
  refine Eq.trans (b := ∑ z, t z * (α z F * β z G)) ?_ ((fact F G).symm.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    by_cases hz : t z = 0
    · simp [hz]
    · rw [eF z hz, eG z hz]
  · refine sum_congr rfl fun z _ => ?_
    rcases (hp z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_mul]
    · rw [hF z hz, hG z hz]

end UniversalClique.RelativeEntropy
