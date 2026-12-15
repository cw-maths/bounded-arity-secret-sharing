module

public import UniversalClique.CorePair
public import UniversalClique.DisjointBanks

/-!
# Constructing the tested pool from local kernels

A vertex has a site-specific probability law. For each distinct pair
of sites the edge kernel specifies a joint law of two arms and a label
given the two vertices. Its arm marginals have to agree with the arm
kernels of their respective endpoints. The diagonal arm may be a dummy
variable. No diagonal edge is ever tested.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open RelativeEntropy

/-- The only required probability data are vertex, arm and edge kernels.
Each choice j may have its own kernels. The two edge identities refer to
each fixed vertex pair, even when the shared arms are correlated. -/
structure PoolKernels (J I V L P : Type) [Fintype V] [Fintype L] [Fintype P] where
  w : J → I → V → ℝ
  p : J → I → V → I → L → ℝ
  edge : J → I → I → V → V → L × L × P → ℝ
  w_nn : ∀ j i v, 0 ≤ w j i v
  w_sum : ∀ j i, ∑ v, w j i v = 1
  p_nn : ∀ j i v k a, 0 ≤ p j i v k a
  p_sum : ∀ j i v k, ∑ a, p j i v k a = 1
  edge_nn : ∀ j i k, i ≠ k → ∀ v u e, 0 ≤ edge j i k v u e
  first : ∀ j i k, i ≠ k → ∀ v u, marginal (edge j i k v u) Prod.fst = p j i v k
  second : ∀ j i k, i ≠ k → ∀ v u, marginal (edge j i k v u) (fun e => e.2.1) = p j k u i

namespace PoolKernels

variable {J I V L P : Type} [Fintype V] [Fintype L] [Fintype P] (b : PoolKernels J I V L P)

theorem edge_sum (j : J) (i k : I) (hne : i ≠ k) (v u : V) :
    ∑ e, b.edge j i k v u e = 1 := by
  simpa only [mul_one, b.first j i k hne v u, b.p_sum] using
    (marginal_sum (b.edge j i k v u) Prod.fst (fun _ => 1)).symm

/-- All tested sites use the same singleton laws for every partner.
The shared coordinate is overwritten from the edge kernel. -/
def core [Fintype I] [DecidableEq I] : Core J I (V × (I → L)) V L (CorePair.Record V I L P) where
  p j i := ArmProduct.site (b.w j i) (b.p j i)
  vertex _ _ := Prod.fst
  arm _ _ k x := x.2 k
  pair j i k := CorePair.mass (b.w j i) (b.w j k) (b.p j i) (b.p j k) (b.edge j i k)
  left _ _ k := CorePair.left k
  right _ i _ := CorePair.right i
  nn j i := ArmProduct.site_nn (b.w_nn j i) (b.p_nn j i)
  norm j i := ArmProduct.site_sum (b.w_sum j i) (b.p_sum j i)
  arms j i := ArmProduct.arms (b.w j i) (b.p_sum j i)
  coupling j i k hne := by
    refine CorePair.coupling i k (b.w_nn j i) (b.w_nn j k) (b.w_sum j i) (b.w_sum j k)
      (b.p_nn j i) (b.p_nn j k) (b.p_sum j i) (b.p_sum j k) (b.edge_nn j i k hne) ?_ ?_
    · intro v u g
      rw [← marginal_sum (b.edge j i k v u) Prod.fst g, b.first j i k hne v u]
    · intro v u g
      rw [← marginal_sum (b.edge j i k v u) (fun e => e.2.1) g, b.second j i k hne v u]

end PoolKernels
end UniversalClique.Disjoint
