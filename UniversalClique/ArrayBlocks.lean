module

public import UniversalClique.ArrayLaw
public import UniversalClique.VertexBlocks

/-!
# History blocks of a no-signalling array

A block keeps both arms and the label of an internal edge, one arm
of a crossing edge, and nothing from a disjoint edge. Thus its view
has a law depending only on its own vertices. Each independent edge
draw can affect at most two disjoint blocks.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy

variable {m : ℕ} {V A L I : Type}

def keepVertices (v₀ : Fin m → V) (S : Finset (Fin m)) (v : Fin m → V) :
    Fin m → V :=
  fun i => if i ∈ S then v i else v₀ i

/-- Unobserved components use a fixed value. Entries below or on the
diagonal never contribute to the history. -/
def keepEdge (x : Fin m × Fin m → A × A × L) (S : Finset (Fin m))
    (e : Fin m × Fin m) (y : A × A × L) : A × A × L :=
  if e.1 < e.2 then
    if e.1 ∈ S then
      if e.2 ∈ S then y else (y.1, (x e).2)
    else
      if e.2 ∈ S then ((x e).1, y.2.1, (x e).2.2) else x e
  else x e

variable [Fintype I]

private theorem two_blocks (B : I → Finset (Fin m))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (x : Fin m × Fin m → A × A × L)
    (e : Fin m × Fin m) :
    ∃ s : Finset I, s.card ≤ 2 ∧
      ∀ i ∉ s, ∀ a b, keepEdge x (B i) e a = keepEdge x (B i) e b := by
  classical
  let blocks (j : Fin m) := univ.filter fun i => j ∈ B i
  have hcard (j : Fin m) : (blocks j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra h
    exact disjoint_left.mp (hd a b h) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  refine ⟨blocks e.1 ∪ blocks e.2,
    (card_union_le _ _).trans (Nat.add_le_add (hcard _) (hcard _)), ?_⟩
  intro i hi a b
  simp only [blocks, mem_union, mem_filter, mem_univ, true_and, not_or] at hi
  simp [keepEdge, hi.1, hi.2]


variable [Fintype V] [Fintype A] [Fintype L] (b : Kernels m V A L)
  (v₀ : Fin m → V) (x : Fin m × Fin m → A × A × L)

theorem history_view (S : Finset (Fin m)) (v : Fin m → V)
    (y : Fin m × Fin m → A × A × L) :
    (records m V A L).hist S (b.draw v y) =
      (records m V A L).hist S
        (b.draw (keepVertices v₀ S v) (fun e => keepEdge x S e (y e))) := by
  rw [hist_eq]
  constructor
  · intro i hi
    apply Prod.ext
    · simp [draw, keepVertices, hi]
    funext k
    rcases lt_trichotomy i k with hik | hik | hik
    · by_cases hk : k ∈ S <;> simp [draw, keepEdge, hik, hi, hk]
    · subst k
      simp [draw]
    · by_cases hk : k ∈ S <;> simp [draw, keepEdge, hik, not_lt_of_ge hik.le, hi, hk]
  · intro i hi k hk hne
    rcases lt_or_gt_of_ne hne with hik | hik
    · simp [label, draw, keepEdge, min_eq_left hik.le, max_eq_right hik.le, hik, hi, hk]
    · simp [label, draw, keepEdge, min_eq_right hik.le, max_eq_left hik.le, hik, hi, hk]

theorem edge_view (S : Finset (Fin m)) (v : Fin m → V)
    (e : Fin m × Fin m) (t : A × A × L → ℝ) :
    (∑ a, b.edges v e a * t (keepEdge x S e a)) =
      ∑ c, marginal (b.edges (keepVertices v₀ S v) e) (keepEdge x S e) c * t c := by
  rw [marginal_sum]
  rcases e with ⟨i,k⟩
  by_cases hik : i < k
  · by_cases hi : i ∈ S
    · by_cases hk : k ∈ S
      · simp [edges, keepVertices, hi, hk]
      have h (u : V) := marginal_sum (b.e (i,k) (v i) u) Prod.fst
        (fun a => t (a, (x (i,k)).2))
      simp only [b.first i k hik] at h
      simpa [edges, keepEdge, keepVertices, hi, hk, hik] using
        (h (v k)).symm.trans (h (v₀ k))
    · by_cases hk : k ∈ S
      · have h (u : V) := marginal_sum (b.e (i,k) u (v k)) (fun z => z.2.1)
          (fun a => t ((x (i,k)).1, a, (x (i,k)).2.2))
        simp only [b.second i k hik] at h
        simpa [edges, keepEdge, keepVertices, hi, hk, hik] using
          (h (v i)).symm.trans (h (v₀ i))
      simp [edges, keepEdge, hi, hk, hik, ← sum_mul, b.e_sum]
  · simp [edges, keepEdge, hik, ← sum_mul, b.e_sum]


theorem witness {X : Type} [Fintype X] (p : X → ℝ) (hp : ∑ a, p a = 1) :
    Nonempty X := by
  obtain ⟨a, _⟩ := nonempty_of_sum_ne_zero (hp.trans_ne one_ne_zero)
  exact ⟨a⟩

/-- The history records of any disjoint family of blocks satisfy the
exponent-two product bound, without a shape or size restriction. -/
theorem blocks (B : I → Finset (Fin m))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ProductBound b.law (fun i => (records m V A L).hist (B i)) 2 := by
  obtain ⟨v₀⟩ := witness b.vertices b.vertices_sum
  let x := fun e : Fin m × Fin m => Classical.choice
    (witness (b.edges v₀ e) (b.e_sum _ _ _))
  let π := fun i => keepVertices v₀ (B i)
  let φ := fun i => keepEdge x (B i)
  refine ReadTwo.productBound_of_edge_views b.law _ b.vertices b.vertices_nn b.vertices_sum
    π b.edges (fun _ _ _ => b.e_nn _ _ _ _) (fun _ _ => b.e_sum _ _ _) univ.toList x b.draw
    (b.law_integrate x) φ (fun i v y => (records m V A L).hist (B i) (b.draw v y))
    (fun i v e => marginal (b.edges v e) (φ i e))
    (fun i => b.history_view v₀ x (B i)) (fun i => b.edge_view v₀ x (B i))
    (two_blocks B hd x) ?_
  apply VertexBlocks.independent b.w b.w_sum B hd π
  intro i v v' he
  funext j
  by_cases h : j ∈ B i
  · simp [π, keepVertices, h, he j h]
  · simp [π, keepVertices, h]

end UniversalClique.ArrayModel.Kernels
