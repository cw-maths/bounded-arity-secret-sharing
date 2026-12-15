module

public import UniversalClique.ArrayConditional
public import UniversalClique.ArrayFactor
public import UniversalClique.FactorFills
public import UniversalClique.SideLocality

/-!
# The pair law after a history

Expose the vertices and the tested edge. The conditional pair law is
a mixture of separate endpoint fillings, each depending only on its
own vertex and shared arm. The mixture formula retains the shared label
for tests that depend on it.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open RelativeEntropy HistoryChain Finset
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (S : Finset (Fin m))

/-- Joint mass of the vertex assignment and shared edge after the history. -/
def exposed (i k : Fin m) (a : History m V A L) (z : (Fin m → V) × A × A × L) : ℝ :=
  b.vertices z.1 * b.atHistory S z.1 a (fun _ => 1) * b.edges z.1 (min i k,max i k) z.2 /
    marginal b.law ((records m V A L).hist S) a

theorem exposed_ne (i k : Fin m) (a : History m V A L) (z : (Fin m → V) × A × A × L)
    (hz : b.exposed S i k a z ≠ 0) : b.atHistory S z.1 a (fun _ => 1) ≠ 0 := by
  intro he
  exact hz (by simp [exposed, he])

theorem exposed_nn (i k : Fin m) (a : History m V A L) (z : (Fin m → V) × A × A × L) :
    0 ≤ b.exposed S i k a z := by
  refine div_nonneg (mul_nonneg (mul_nonneg (b.vertices_nn _) ?_)
    (b.e_nn _ _ _ _)) (marginal_nonneg b.law_nn _ _)
  exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => b.e_nn _ _ _ _)
    (by split <;> norm_num)

/-- Integrate the fixed-vertex identity against the vertices and divide
by the mass of the specified history. -/
theorem factor_given (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (a : History m V A L) (f g : Increment m V A L → ℝ) (l : L → ℝ) :
    (∑ x, (records m V A L).two b.law S i k a x * (f x.1 * g x.2.1 * l x.2.2)) =
      ∑ z, b.exposed S i k a z *
        (b.side S i k z.1 a z.2 f * b.side S k i z.1 a z.2 g * l z.2.2.2) := by
  rw [Records.two, given_test, b.law_test, div_eq_mul_inv, sum_mul, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  have h := b.factor S i k hi hk hne v a f g (fun e => l e.2.2)
  rw [← div_eq_mul_inv]
  refine Eq.trans (b := b.vertices v * b.atHistory S v a (fun y =>
      f ((records m V A L).inc S i (b.draw v y)) *
      g ((records m V A L).inc S k (b.draw v y)) * l (y (min i k,max i k)).2.2) /
    marginal b.law ((records m V A L).hist S) a) ?_ ?_
  · apply congrArg (fun x => b.vertices v * x / marginal b.law ((records m V A L).hist S) a)
    unfold atHistory
    apply sum_congr rfl
    intro y _
    by_cases he : (records m V A L).hist S (b.draw v y) = a
    · simp only [ite_eq_left he]
      rfl
    · simp only [ite_eq_right he]
  rw [h, mul_sum, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  unfold exposed
  ring

/-- Once the endpoint vertex and arm have been exposed, information at
the opposite site does not change the remaining filling distribution. -/
theorem fillings (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (a : History m V A L) :
    SeparateFillings ((records m V A L).left S i k) ((records m V A L).right S i k)
      ((records m V A L).two b.law S i k a) := by
  let r := records m V A L
  have hp : ∀ x, 0 ≤ r.two b.law S i k a x :=
    given_nn (r.hist S) (r.joint S i k) b.law_nn a
  refine fillings_of_factor (r.left S i k) (r.right S i k) hp (b.exposed S i k a)
    (fun z => (z.1 i, if i < k then z.2.1 else z.2.2.1))
    (fun z => (z.1 k, if k < i then z.2.1 else z.2.2.1))
    (fun z => b.side S i k z.1 a z.2) (fun z => b.side S k i z.1 a z.2) ?_
    (fun z hz => b.side_one S i k z.1 a z.2 (b.exposed_ne S i k a z hz))
    (fun z hz => b.side_one S k i z.1 a z.2 (b.exposed_ne S i k a z hz))
    (fun z => b.side_mul S i k hne z.1 a z.2)
    (fun z => b.side_mul S k i hne.symm z.1 a z.2) ?_ ?_
  · intro f g
    change (∑ x, r.two b.law S i k a x * (f x.1 * g x.2.1)) = _
    simpa only [mul_one] using b.factor_given S i k hi hk hne a f g (fun _ => 1)
  · intro f
    obtain ⟨M,hM⟩ := b.side_locality S i k hi hk hne a f
    exact ⟨M, fun z hz => hM z.1 (b.exposed_ne S i k a z hz) z.2⟩
  · intro g
    obtain ⟨M,hM⟩ := b.side_locality S k i hk hi hne.symm a g
    exact ⟨M, fun z hz => hM z.1 (b.exposed_ne S i k a z hz) z.2⟩

end UniversalClique.ArrayModel.Kernels
