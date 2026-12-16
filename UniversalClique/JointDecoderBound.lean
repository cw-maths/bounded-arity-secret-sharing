module

public import UniversalClique.JointDecoder
public import UniversalClique.JointApproximation

/-!
# A single joint error bound for the two comparisons

Generate public decoder bits from the public part of the native
record, then use the separate site and pair kernels. All records,
including one-zero bits and the final pair answers, are retained.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore RelativeEntropy MergeUpper
open scoped Classical

variable {V J I W X Y : Type} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
  [Fintype X] [Fintype Y] {D : ℕ}

set_option synthInstance.maxSize 4096 in
theorem JointOn.combined {s : J → Finset V} {i j : J → V} {q : Space I W X D → ℝ}
    {a : V ↪ I} {dec : V → V → W → X → X → Bool} {native : W → (I → Option X) → Y}
    {S : Finset I} {d k l : ℕ} {ε : ℝ} (h : JointOn s i j q a dec native S d k l ε) :
    let m := read (D := D) (fun _ => native)
    let x := block m univ l
    let c := block m S l
    let g := publicBits (D := D) a dec k
    ∃ (F : V → Public V k × Display I Y D → Site V d → ℝ)
      (K : J → Public V d × Display I Y D × (V → Option (Site V d)) → Bool → ℝ),
      (∀ i t b, 0 ≤ F i t b) ∧ (∀ i t, ∑ b, F i t b = 1) ∧
      (∀ j t b, 0 ≤ K j t b) ∧ (∀ j t, ∑ b, K j t b = 1) ∧
      tv (marginal q (fun z => ((fun u => pair a dec (i u) (j u) z),
        (fun v => site a dec d v z),g z,x z)))
        (fun w => marginal (fun z => q z * kernel q g c z w.2.2.1) x w.2.2.2 *
          (∏ v, F v (localSite a k v w.2.2) (w.2.1 v)) *
          ∏ u, K u (localPair a d k (s u) w.2) (w.1 u)) ≤ 2 * ε := by
  intro m x c g
  rw [two_mul]
  exact joint_approximation q g x c (site a dec d) (fun u => pair a dec (i u) (j u))
    (localSite a k) (fun u => localPair a d k (s u)) ε ε h.2 h.1

end UniversalClique.Replica.TargetBits
