module

public import UniversalClique.SplitProduct
public import UniversalClique.SplitReplicaZero
public import UniversalClique.ReplicaInputs

/-!
# Reading a native likelihood predictor from the replica display

At a visible support a native mark reports the rounded likelihood of
the supplied copies. All other supports give the same missing symbol.
One positive replica suffices for the synthetic roles. No decoder bit
is needed for the readout.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset RelativeEntropy FiniteScore
open scoped Classical

theorem design_for_split (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L), t ≤ n ∧ 0 < d ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
          v.Predictable n d t (Subtype.val ∘ r) ε p := by
  obtain ⟨n,d,L,q,hn,hd,hq,H⟩ := design_for_keys t ht C ε hc hε
  let r (x : ℝ) : ↥L := ⟨q (max x 0),hq _ (le_max_right _ _)⟩
  refine ⟨n,d,L,r,hn,hd,?_⟩
  intro k hk X _ v hw p hp U hU
  obtain ⟨f,hf,he⟩ := H k hk X v hw p hp U hU
  refine ⟨f,?_,he⟩
  have hh : rounded (Subtype.val ∘ r) (v.likelihood n d p) = rounded q (v.likelihood n d p) := by
    funext A z
    have hnn : 0 ≤ v.likelihood n d p A z := by
      rw [show z = (z.1,z.2) from rfl,v.likelihood_ratio]
      exact div_nonneg (marginal_nonneg (weights_nn _) _ _)
        (marginal_nonneg (v.reference_nn p hp) _ _)
    simp only [rounded,Function.comp_apply,r,max_eq_left hnn]
  rw [hh]
  exact hf

namespace FiniteSetup

variable {n d k D : ℕ} {X Y Z : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (s : Sample n d k) (U : Finset (Fin n)) (r : ℝ → Z)

def splitMark (w : X × X) (a : Fin k → Option X) : Option Z :=
  let H := univ.filter fun i => (a i).isSome
  if ∃ A, Visible U d A ∧ A.map s = H then
    some (r (marginal (weights v.keyLaw) (observe H) (w.1,a) /
      marginal (v.reference p) (observe H) (w.1,a)))
  else none

theorem splitMark_observe (A : Finset (Role n d)) (hv : Visible U d A)
    (z : X × (Fin k → X)) (m : X) :
    v.splitMark p s U r (z.1,m) (observe (A.map s) z).2 =
      some (r (v.likelihood n d p A (s,z))) := by
  have he : (univ.filter fun i => ((observe (A.map s) z).2 i).isSome) = A.map s := by
    ext i
    by_cases h : i ∈ A.map s <;> simp [observe,h,-mem_map]
  have ha : ∃ B, Visible U d B ∧ B.map s = A.map s := ⟨A,hv,rfl⟩
  simp only [splitMark,he,ite_eq_left ha,likelihood_ratio,ratio]
  rfl

variable (c : Z → ℝ) (F : Bool → X × X → (Fin k → Option X) → Y)
  (hF : ∀ w a w' a', F false w a = F false w' a' →
    v.splitMark p s U r w a = v.splitMark p s U r w' a')
  (f : Sample n d k × (X × (Fin k → X)) → ℝ)
  (hf : Reads (view (rounded (c ∘ r) (v.likelihood n d p)) U d) f) (b : Fin D)
  {P : Finset (Fin k)}

include hF hf in
theorem splitPredictor_reads :
    Reads (Replica.base (Replica.read F) (b.val+1))
      (fun z : SplitSpace k D X => f (s,repChosen P b z)) := by
  intro z z' hz
  apply hf
  funext A
  by_cases hv : Visible U d A
  · let a : Replica.Address (Fin k) D := fun i =>
      if i ∈ A.map s then some (if i ∈ P then none else some b) else none
    have ho : Replica.Old (b.val+1) a := by
      intro i j hj
      by_cases hi : i ∈ A.map s
      · by_cases h : i ∈ P
        · simp [a,hi,h,-mem_map] at hj
        have he : b = j := by simpa [a,hi,h,-mem_map] using hj
        rw [← he]
        exact Nat.lt_succ_self _
      simp [a,hi,-mem_map] at hj
    have hm := (Replica.display_eq _).mp hz false a ⟨ho,by simp⟩
    have ht (y : SplitSpace k D X) :
        (fun i => (a i).map (y.2 i)) = (observe (A.map s) (repChosen P b y)).2 := by
      funext i
      by_cases hi : i ∈ A.map s <;> simp [a,observe,repChosen]
    unfold Replica.read at hm
    rw [ht,ht] at hm
    have he := hF _ _ _ _ hm
    change v.splitMark p s U r ((repChosen P b z).1,z.1.2)
        (observe (A.map s) (repChosen P b z)).2 =
      v.splitMark p s U r ((repChosen P b z').1,z'.1.2)
        (observe (A.map s) (repChosen P b z')).2 at he
    rw [v.splitMark_observe p s U r A hv,v.splitMark_observe p s U r A hv] at he
    simp only [view,ite_eq_left hv,rounded,Function.comp_apply]
    exact congrArg c (Option.some.inj he)
  simp only [view,ite_eq_right hv]

include hF hf in
theorem splitPredictor_block :
    Reads (Replica.block (Replica.read F) univ (b.val+1))
      (fun z : SplitSpace k D X => f (s,repChosen P b z)) := by
  intro z z' hz
  apply v.splitPredictor_reads p s U r c F hF f hf b z z'
  exact (Replica.display_eq _).mpr fun t a ha =>
    (Replica.display_eq _).mp hz t a ⟨ha.1,subset_univ _⟩

end FiniteSetup

end UniversalClique
