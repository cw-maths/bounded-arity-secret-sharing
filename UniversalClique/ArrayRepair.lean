module

public import UniversalClique.ResampleEdges

/-!
# Exact no-signalling arrays from local prediction errors

The input is an arbitrary joint draw of vertices and edges. Compare
each edge and each arm to its own candidate conditional law, retaining
the vertices and every other edge. The output has both exact arm
identities, including at vertex pairs of zero probability.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open ArrayModel RelativeEntropy MergeUpper Finset
open scoped Classical

abbrev Pair (m : ℕ) := Fin m × Fin m
abbrev Mark (A L : Type) := A × A × L

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (w : Fin m → V → ℝ) (a : Fin m → Fin m → V → A → ℝ)
  (k : Pair m → V → V → Mark A L → ℝ)

theorem repair_kernels (dummy : A)
    (hw : ∀ i u, 0 ≤ w i u) (hw1 : ∀ i, ∑ u, w i u = 1)
    (ha : ∀ i j u x, 0 ≤ a i j u x) (ha1 : ∀ i j u, ∑ x, a i j u x = 1)
    (hk : ∀ i u t x, 0 ≤ k i u t x) (hk1 : ∀ i u t, ∑ x, k i u t x = 1) :
    ∃ b : Kernels m V A L, b.dummy = dummy ∧ b.w = w ∧ b.p = a ∧
      (∀ i u t, marginal (b.e i u t) (fun x => x.2.2) = marginal (k i u t) (fun x => x.2.2)) ∧
      (∀ i, ¬ i.1 < i.2 → b.e i = k i) ∧
      ∀ i, i.1 < i.2 → ∀ u t, tv (k i u t) (b.e i u t) ≤
        tv (marginal (k i u t) Prod.fst) (a i.1 i.2 u) +
        tv (marginal (k i u t) (fun x => x.2.1)) (a i.2 i.1 t) := by
  choose q hq hq1 hfst hsnd hl ht using fun (i : Pair m) u t =>
    repair_edge (k i u t) (a i.1 i.2 u) (a i.2 i.1 t) (hk i u t) (hk1 i u t)
      (ha _ _ _) (ha1 _ _ _) (ha _ _ _) (ha1 _ _ _)
  let b : Kernels m V A L := {
    dummy := dummy
    w := w
    p := a
    e := fun i => if i.1 < i.2 then q i else k i
    w_nn := hw
    w_sum := hw1
    p_nn := ha
    p_sum := ha1
    e_nn := by
      intro i
      split
      · exact hq i
      exact hk i
    e_sum := by
      intro i
      split
      · exact hq1 i
      exact hk1 i
    first := by
      intro i j hij
      simp only [ite_eq_left hij]
      exact hfst (i,j)
    second := by
      intro i j hij
      simp only [ite_eq_left hij]
      exact hsnd (i,j)
  }
  refine ⟨b,rfl,rfl,rfl,?_,?_,?_⟩
  · intro i u t
    by_cases h : i.1 < i.2
    · simpa only [b,ite_eq_left h] using hl i u t
    simp only [b,ite_eq_right h]
  · intro i hi
    simp only [b,ite_eq_right hi]
  intro i hi u t
  simpa only [b,ite_eq_left hi] using ht i u t

end UniversalClique.ArmRepair
