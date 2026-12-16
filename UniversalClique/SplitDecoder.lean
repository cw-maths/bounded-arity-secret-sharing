module

public import UniversalClique.JointDecoder
public import UniversalClique.SplitTruncate

/-!
# The two finite comparisons of (7) under the actual split reference

The total number of target and outside roles is fixed first. Native
observations are rounded likelihoods on visible supports. Decoder tests
can be arbitrary functions of the random assignment, public observation,
message, and the two selected values. Both estimates use the very same
sample and the same three depths.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore
open scoped Classical

set_option synthInstance.maxSize 4096 in
/-- The score alphabet can be refined after the outside size and probe
interval are chosen. The same interval works for every such refinement. -/
theorem split_refined_intervals (m t : ℕ) (hm : 2 ≤ m) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (next : ℕ → ℕ),
      t ≤ n ∧ 0 < d ∧ ∀ c, c+1 < next c ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ D ≥ next c, ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ (b : Sample n d k) (U : Finset (Fin n)) (T B : Finset (Role n d))
          (a : Fin m ↪ Fin k) (dec : Fin m → Fin m → (Sample n d k × X × X) → X → X → Bool)
          (S : Finset (Fin k)) (Y : Type) [Fintype Y]
          (mark : Sample n d k × X × X → (Fin k → Option X) → Y),
          (∀ w x w' x', mark w x = mark w' x' →
            v.mixMark p b U r w x = v.mixMark p b U r w' x') →
          U.card = t → T ∪ B = native d U → univ.map a = T.map b →
          B.map b ⊆ S → (∀ i, a i ∉ S) →
          ∃ u g l : ℕ, c+1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < next c ∧
            Replica.TargetBits.JointVersions (v.mixProduct p b T D)
              (v.mixSplit p b T B D) a dec mark S u g l ε := by
  obtain ⟨n,d,L,r,M,hn,hd,hM,truncate⟩ := split_truncation t ht C (ε/3) hc (by positivity)
  choose next hnxt H using fun c : ℕ =>
    Replica.TargetBits.joint_decoder_versions m (c+1) M ε hM hε
  refine ⟨n,d,L,r,next,hn,hd,fun c => ⟨hnxt c,?_⟩⟩
  intro k hk D hD X _ v hw p hp b U T B a dec S Y _ mark hmks hu htb ha hs hS
  let _ : Nonempty (Sample n d k) := ⟨b⟩
  have hcard : 2 ≤ T.card := by
    have he := congrArg Finset.card ha
    simp only [card_map,card_univ,Fintype.card_fin] at he
    exact hm.trans_eq he
  obtain ⟨R,A,hR,hA,hr',ha',he⟩ := truncate k hk X v hw p hp b U T B D hu htb hcard (by have := hnxt c; omega)
  have hv : Replica.VisibleInput S (c+1) R := by
    intro z z' hz
    apply hR
    exact Replica.display_reads _ (fun _ _ t => ⟨Replica.old_mono (Nat.zero_le (c+1)) t.1,
      t.2.trans hs⟩) z z' hz
  have hA' : Reads (Replica.block (Replica.read (fun _ => mark)) univ (c+1)) A := by
    intro z z' h
    apply hA
    refine (Replica.display_eq _).mpr fun i x hx => ?_
    dsimp only [Replica.read]
    apply hmks
    exact (Replica.display_eq _).mp h i x
      ⟨Replica.old_mono (Nat.succ_le_succ (Nat.zero_le c)) hx.1,hx.2⟩
  exact H c D hD (Fin k) _ X Y (v.mixLatent T) (mixKeys p b) mark
    a dec S R A (v.mixSplit p b T B D) (inferInstance : Fintype (MixSpace n d k D X))
    (v.mixLatent_nn T) (v.mixLatent_sum T)
    (fun _ _ => hp.nonneg _ _) (fun _ _ => hp.norm _ _) hS
    (v.mixSplit_nn p b T B D hp) hv hA' hr' ha' he

set_option synthInstance.maxSize 4096 in
theorem split_decoder_intervals (m t : ℕ) (hm : 2 ≤ m) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (next : ℕ → ℕ),
      t ≤ n ∧ 0 < d ∧ ∀ c, c+1 < next c ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ D ≥ next c, ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ (b : Sample n d k) (U : Finset (Fin n)) (T B : Finset (Role n d))
          (a : Fin m ↪ Fin k) (dec : Fin m → Fin m → (Sample n d k × X × X) → X → X → Bool)
          (S : Finset (Fin k)),
          U.card = t → T ∪ B = native d U → univ.map a = T.map b →
          B.map b ⊆ S → (∀ i, a i ∉ S) →
          ∃ u g l : ℕ, c+1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < next c ∧
            Replica.TargetBits.JointVersions (v.mixProduct p b T D)
              (v.mixSplit p b T B D) a dec (v.mixMark p b U r) S u g l ε := by
  obtain ⟨n,d,L,r,next,hn,hd,H⟩ := split_refined_intervals m t hm ht C ε hc hε
  refine ⟨n,d,L,r,next,hn,hd,fun c => ⟨(H c).1,?_⟩⟩
  intro k hk D hD X _ v hw p hp b U T B a dec S
  exact (H c).2 k hk D hD X v hw p hp b U T B a dec S (Option ↥L)
    (v.mixMark p b U r) (fun _ _ _ _ h => h)

set_option synthInstance.maxSize 4096 in
theorem split_decoder_versions (m t : ℕ) (hm : 2 ≤ m) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (N : ℕ), t ≤ n ∧ 0 < d ∧ 1 < N ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ D ≥ N, ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ (b : Sample n d k) (U : Finset (Fin n)) (T B : Finset (Role n d))
          (a : Fin m ↪ Fin k) (dec : Fin m → Fin m → (Sample n d k × X × X) → X → X → Bool)
          (S : Finset (Fin k)),
          U.card = t → T ∪ B = native d U → univ.map a = T.map b →
          B.map b ⊆ S → (∀ i, a i ∉ S) →
          ∃ u g l : ℕ, 1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < N ∧
            Replica.TargetBits.JointVersions (v.mixProduct p b T D)
              (v.mixSplit p b T B D) a dec (v.mixMark p b U r) S u g l ε := by
  obtain ⟨n,d,L,r,next,hn,hd,H⟩ := split_decoder_intervals m t hm ht C ε hc hε
  exact ⟨n,d,L,r,next 0,hn,hd,H 0⟩

set_option synthInstance.maxSize 4096 in
theorem split_decoder (m t : ℕ) (hm : 2 ≤ m) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (N : ℕ), t ≤ n ∧ 0 < d ∧ 1 < N ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ D ≥ N, ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ (b : Sample n d k) (U : Finset (Fin n)) (T B : Finset (Role n d))
          (a : Fin m ↪ Fin k) (dec : Fin m → Fin m → (Sample n d k × X × X) → X → X → Bool)
          (S : Finset (Fin k)),
          U.card = t → T ∪ B = native d U → univ.map a = T.map b →
          B.map b ⊆ S → (∀ i, a i ∉ S) →
          ∃ u g l : ℕ, 1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < N ∧
            Replica.TargetBits.Joint (v.mixSplit p b T B D) a dec (v.mixMark p b U r) S u g l ε := by
  obtain ⟨n,d,L,r,N,hn,hd,hN,H⟩ := split_decoder_versions m t hm ht C ε hc hε
  refine ⟨n,d,L,r,N,hn,hd,hN,?_⟩
  intro k hk D hD X _ v hw p hp b U T B a dec S hu htb ha hs hS
  obtain ⟨u,g,l,h₁,h₂,h₃,h₄,h₅⟩ := H k hk D hD X v hw p hp b U T B a dec S hu htb ha hs hS
  exact ⟨u,g,l,h₁,h₂,h₃,h₄,h₅.forget⟩

end UniversalClique.FiniteSetup
