module

public import UniversalClique.IndependentColumns
public import UniversalClique.Parameters

/-!
# Information spent by a random tested pair

Pack disjoint pairs within the tested pool. This avoids any need to
average over the random partition a second time. The size parameter
in the final finite estimate can be taken to be the pool size itself.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open RelativeEntropy

variable {J I Y V M Z A B U W : Type}
  [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z] [Fintype U] [Fintype W]
  [Fintype I] [DecidableEq I]

theorem Plan.draw_average (b : Plan J I Y V M Z A B U W) (f : J → I → I → ℝ) :
    (∑ z, b.draw z * f z.1 z.2.1 z.2.2.1) =
      ∑ j, b.w j * ((∑ i, ∑ k, if i = k then 0 else f j i k) /
        ((Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ))) := by
  simp only [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases h : i = k
  · simp [draw, h]
  have hnorm : ∑ z, b.core.pair j i k z = 1 := by
    simpa only [mul_one, b.core.norm] using (b.core.coupling j i k h).left (fun _ => 1)
  simp only [draw, ite_eq_right h, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
    hnorm, mul_one]
  ring

namespace External

variable {H T F X L : Type} [Fintype H] [Fintype T] [Fintype F] [Fintype X] [Fintype L]
  [DecidableEq F] (g : External J I V H T F X L)

/-- A single reference history, before choosing a pair. -/
structure Reference (ρ : J → H → ℝ) : Prop where
  nn : ∀ j h, 0 ≤ ρ j h
  norm : ∀ j, ∑ h, ρ j h = 1
  dom : ∀ j h, 0 < g.hist j h → 0 < ρ j h
  product : ∀ j, g.ProductColumns j (ρ j)

/-- The factor 2 comes from testing two of the columns. The weaker
denominator n - R suffices for the uniform exclusion theorem. -/
theorem cost_le (b : Plan J I Y V M Z A B U W) {ρ : J → H → ℝ} (href : g.Reference ρ)
    {C : ℝ} {R : ℕ} (hC : 0 ≤ C) (hr : 0 < R) (hrn : R < Fintype.card I)
    (hcost : ∑ j, b.w j * kl (g.hist j) (ρ j) ≤ 4 * C * R) :
    (g.discard b.core).cost b.draw ≤ Merge.columnCost C R (Fintype.card I) := by
  have hm : 2 ≤ Fintype.card I := by omega
  have ha : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hb : (R : ℝ) < Fintype.card I := by exact_mod_cast hrn
  have hn : 0 < (Fintype.card I : ℝ) - 1 := by linarith
  rw [g.cost_eq, b.draw_average]
  calc
    _ ≤ ∑ j, (2 / ((Fintype.card I : ℝ) - 1)) * (b.w j * kl (g.hist j) (ρ j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := g.columnLaw_of_product j (ρ j) (href.nn j) (href.norm j)
        (href.dom j) (href.product j)
      refine (mul_le_mul_of_nonneg_left (g.mean_pairCost_le j (ρ j) hm h) (b.prob j)).trans_eq ?_
      ring
    _ ≤ 2 / ((Fintype.card I : ℝ) - 1) * (4 * C * R) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = 8 * C * R / ((Fintype.card I : ℝ) - 1) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hb) (by linarith)

end External
end UniversalClique.Disjoint
