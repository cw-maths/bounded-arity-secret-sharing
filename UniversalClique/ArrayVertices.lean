module

public import UniversalClique.ArrayBlocks
public import UniversalClique.ArrayConditional

/-!
# Vertices outside the observed history

After integrating out the edges, a history test depends only on vertices
inside its block. The complementary coordinates keep their original
joint law on every history of positive mass. In particular the endpoints
of a fresh pair still have independent vertices.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy HistoryChain
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (S : Finset (Fin m))

/-- The conditional expectation of a history test given the vertices
is a function of the vertices of the block alone. -/
theorem history_test (t : History m V A L → ℝ) :
    ∃ H : (Fin m → V) → ℝ,
      (∀ x y, (∀ i ∈ S, x i = y i) → H x = H y) ∧
      ∀ v, (∑ y, (∏ e, b.edges v e (y e)) *
        t ((records m V A L).hist S (b.draw v y))) = H v := by
  obtain ⟨v₀⟩ := witness b.vertices b.vertices_sum
  let x := fun e : Fin m × Fin m => Classical.choice
    (witness (b.edges v₀ e) (b.e_sum _ _ _))
  obtain ⟨h, hh⟩ := ReadTwo.locality
    (fun _ : Unit => (records m V A L).hist S) (fun _ => keepVertices v₀ S)
    b.edges univ.toList x b.draw (fun _ => keepEdge x S)
    (fun _ v y => (records m V A L).hist S (b.draw v y))
    (fun _ v e => marginal (b.edges v e) (keepEdge x S e))
    (fun _ => b.history_view v₀ x S) (fun _ => b.edge_view v₀ x S) () t
  refine ⟨fun v => h (keepVertices v₀ S v), ?_, ?_⟩
  · intro v w he
    apply congrArg h
    funext i
    by_cases hi : i ∈ S
    · simp [keepVertices,hi,he i hi]
    · simp [keepVertices,hi]
  · intro v
    rw [← integrate_product (b.edges v) (fun _ => b.e_sum _ _ _) x]
    exact hh v

/-- The test of the outside vertices may couple all of them. -/
theorem history_vertices (t : History m V A L → ℝ) (f : (Fin m → V) → ℝ)
    (hf : ∀ x y, (∀ i ∉ S, x i = y i) → f x = f y) :
    (∑ z, b.law z * (t ((records m V A L).hist S z) * f (fun i => (z.1 i).1))) =
      (∑ z, b.law z * t ((records m V A L).hist S z)) * ∑ v, b.vertices v * f v := by
  obtain ⟨H,hH,he⟩ := b.history_test S t
  rw [b.law_test, b.law_test]
  change (∑ v, b.vertices v * ∑ y, (∏ e, b.edges v e (y e)) *
      (t ((records m V A L).hist S (b.draw v y)) * f v)) = _
  simp only [← mul_assoc, ← sum_mul, he]
  simpa only [vertices, mul_assoc] using VertexBlocks.factor_on b.w b.w_sum H f S hH hf

/-- Given a positive history, any observed function of the fresh
vertices has the same expectation as under the original product. -/
theorem fresh_test {X : Type} [Fintype X] (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist S) a)
    (x : Outcome m V A L → X) (g : X → ℝ) (f : (Fin m → V) → ℝ)
    (he : ∀ z, g (x z) = f (fun i => (z.1 i).1))
    (hf : ∀ u v, (∀ i ∉ S, u i = v i) → f u = f v) :
    (∑ z, given b.law ((records m V A L).hist S) x a z * g z) =
      ∑ v, b.vertices v * f v := by
  rw [given_test, div_eq_iff ha.ne', mul_comm]
  have h := b.history_vertices S (fun u => if u = a then 1 else 0) f hf
  have hh : (∑ z, b.law z * (if (records m V A L).hist S z = a then 1 else 0)) =
      marginal b.law ((records m V A L).hist S) a := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : (records m V A L).hist S z = a <;> simp [hz]
  rw [hh] at h
  simpa only [he, ite_mul, one_mul, zero_mul] using h

theorem vertices_given (i j : Fin m) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j)
    (a : History m V A L) (ha : 0 < marginal b.law ((records m V A L).hist S) a) :
    IndependentVertices ((records m V A L).left S i j) ((records m V A L).right S i j)
      ((records m V A L).two b.law S i j a) := by
  intro f g
  let z := (records m V A L).joint S i j
  have hx := b.fresh_test S a ha z (fun x => f x.1.1.1) (fun v => f (v i))
    (fun _ => rfl) (fun _ _ h => congrArg f (h i hi))
  have hy := b.fresh_test S a ha z (fun x => g x.2.1.1.1) (fun v => g (v j))
    (fun _ => rfl) (fun _ _ h => congrArg g (h j hj))
  have hxy := b.fresh_test S a ha z (fun x => f x.1.1.1 * g x.2.1.1.1)
    (fun v => f (v i) * g (v j)) (fun _ => rfl) (fun _ _ h => by rw [h i hi,h j hj])
  refine hxy.trans (Eq.trans ?_ (congrArg₂ (· * ·) hx.symm hy.symm))
  exact VertexBlocks.factor_on b.w b.w_sum (fun v => f (v i)) (fun v => g (v j)) {i}
    (fun _ _ h => congrArg f (h i (mem_singleton_self i)))
    (fun _ _ h => congrArg g (h j (by simpa using hne.symm)))

end UniversalClique.ArrayModel.Kernels
