module

public import UniversalClique.GridReveal
public import UniversalClique.NativeDisclosure
public import UniversalClique.NativePlacement

/-!
# Transporting projected tests to the selected pair

Precomposition of a uniform assignment by any permutation of the slots
preserves the distribution, even for permutations moving a row to a
column. A prediction for the distinguished edge therefore applies
directly to the selected edge with its own retained observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open FiniteScore RelativeEntropy
open scoped Classical

namespace ArmRepair

theorem Predicts.map {Ω X Y H U : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype H]
    {p : Ω → ℝ} {x : Ω → X} {r : Ω → H} {l : H → U} {ε : ℝ}
    (he : Predicts p x r l ε) (g : X → Y) : Predicts p (g ∘ x) r l ε := by
  obtain ⟨k,hk,hk1,ht⟩ := he
  refine ⟨fun u => marginal (k u) g, fun u => marginal_nonneg (hk u) g,
    fun u => (total _ _).trans (hk1 u), ?_⟩
  exact (err_project p x r (fun t => k (l t)) g).trans ht

end ArmRepair

namespace Grid

open ArmRepair

variable {R d q : ℕ} {P W X Y H U : Type}

def move (π : Equiv.Perm (Slots 1 R)) (z : W × Assignment 1 R P) :
    W × Assignment 1 R P := (z.1,π.toEmbedding.trans z.2)

variable [Fintype P] [DecidableEq P] [Fintype W]

theorem move_marginal (p : W → ℝ) (π : Equiv.Perm (Slots 1 R))
    (x : W × Assignment 1 R P → X) :
    marginal (uniform 1 R P p) (fun z => x (move π z)) =
      marginal (uniform 1 R P p) x := by
  let σ : Equiv.Perm (W × Assignment 1 R P) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.embeddingCongr π.symm (Equiv.refl _))
  funext a
  exact Equiv.sum_comp σ (fun z => if x z = a then uniform 1 R P p z else 0)

theorem move_err [Fintype X] [Fintype H] (p : W → ℝ) (π : Equiv.Perm (Slots 1 R))
    (x : W × Assignment 1 R P → X) (r : W × Assignment 1 R P → H) (k : H → X → ℝ) :
    err (uniform 1 R P p) (fun z => x (move π z)) (fun z => r (move π z)) k =
      err (uniform 1 R P p) x r k := by
  rw [err,err,move_marginal p π (fun z => (x z,r z)),move_marginal]

theorem Projected.predicts [Fintype X] [Nonempty X] [Fintype H]
    {p : W → ℝ} {m : Marks 1 R (W × Assignment 1 R P) Y} {φ : Y → X} {ε : ℝ}
    (h : Projected (uniform 1 R P p) m φ d q ε) (hp : ∀ z, 0 ≤ p z)
    (π : Equiv.Perm (Slots 1 R)) (x : W × Assignment 1 R P → X)
    (r : W × Assignment 1 R P → H) (l : H → U)
    (hx : ∀ z, x (move π z) = φ (edge m 0 0 z))
    (hs : Reads (fun z => l (r (move π z))) (view m 0 0 d))
    (hr : Reads (records m (d+q)) (fun z => r (move π z))) :
    Predicts (uniform 1 R P p) x r l ε := by
  obtain ⟨k,hk,hk1,ht⟩ := h.local_law (uniform_nn p hp) _ hs
  refine ⟨k,hk,hk1,?_⟩
  rw [← move_err p π x r,funext hx]
  exact ht H (fun z => r (move π z)) l hr (fun _ => rfl)

end Grid

end UniversalClique
