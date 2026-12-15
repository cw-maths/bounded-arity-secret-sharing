module

public import UniversalClique.ArrayArms
public import UniversalClique.ArrayBlocks
public import UniversalClique.ArrayFillings
public import UniversalClique.ArrayVertices
public import UniversalClique.GlobalTests

/-!
# The global record model of the finite reference array

Only the vertex and edge kernels are given. The record, independence,
and conditional filling properties are consequences of the array law.
-/

@[expose] public section

namespace UniversalClique.ArrayModel.Kernels

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L)

/-- The independent vertices and conditionally independent no-signalling
edge kernels realize the global hypotheses on the reference. -/
theorem model : (records m V A L).Model b.law where
  empty := ArrayModel.empty m V A L
  single := ArrayModel.single
  double := ArrayModel.double
  blocks _ _ _ B _ hd := b.blocks B hd
  arms S i hi a _ := b.arms S i hi a
  fillings S i k hi hk hne a _ := b.fillings S i k hi hk hne a
  independent := b.vertices_given

end UniversalClique.ArrayModel.Kernels
