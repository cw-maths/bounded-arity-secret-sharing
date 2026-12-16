module

public import UniversalClique.SplitDecoder
public import UniversalClique.NativeDecoderProbesBits

/-!
# Instantiating the split estimates with the physical decoding tests

Allocate m target roles and t - m outside roles. A single family of
tests works for every assignment. It is chosen before the three sampling
depths and is correct for every pair throughout the good event.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore
open scoped Classical

def assignedTest {n d m k : ℕ} {X : Type} (test : Native.PhysicalTests k X)
    (a : Fin m ↪ Role n d) (i j : Fin m) (w : Sample n d k × X × X) (x y : X) : Bool :=
  test ((univ.map a).map w.1) (w.1 (a i)) (w.1 (a j)) (w.2.1,w.2.2,x,y)

theorem allocate_split_roles (m t n d : ℕ) (hmt : m ≤ t) (hn : t ≤ n) :
    ∃ (U : Finset (Fin n)) (a : Fin m ↪ Role n d) (B : Finset (Role n d)),
      U.card = t ∧ B.card = t - m ∧ Disjoint (univ.map a) B ∧
      univ.map a ∪ B = native d U := by
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show t ≤ (univ : Finset (Fin n)).card by simpa using hn)
  have hc : (native d U).card = t := by rw [native,card_map,hu]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card ↥(native d U) by simpa [hc] using hmt)
  let e : Fin m ↪ Role n d := a.trans (Function.Embedding.subtype _)
  have hs : univ.map e ⊆ native d U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (a i).property
  refine ⟨U,e,native d U \ univ.map e,hu,?_,disjoint_sdiff_self_right,?_⟩
  · rw [card_sdiff_of_subset hs,hc,card_map,card_univ,Fintype.card_fin]
  exact union_sdiff_of_subset hs

set_option synthInstance.maxSize 4096 in
theorem physical_split_decoder_versions (m t : ℕ) (hm : 2 ≤ m) (hmt : m ≤ t) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (N : ℕ) (U : Finset (Fin n))
      (a : Fin m ↪ Role n d) (B : Finset (Role n d)),
      t ≤ n ∧ 0 < d ∧ 1 < N ∧ U.card = t ∧ B.card = t - m ∧
      Disjoint (univ.map a) B ∧ univ.map a ∪ B = native d U ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X)
        (δ : ℝ), v.setup.Within C → v.Accurate δ →
        ∃ (test : Native.PhysicalTests k X) (good : RecordSpace k X → Bool),
          (v.law.map good false).toReal ≤ δ ∧
          (∀ T : Finset (Fin k), 2 ≤ T.card → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ z, good z = true →
            test T i j (z.2.1,z.2.2.2 T,z.2.2.1 i,z.2.2.1 j) = z.1) ∧
          ∃ p, v.Marginals p ∧ ∀ D ≥ N, ∃ (b : Sample n d k) (u g l : ℕ),
            1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < N ∧
            Replica.TargetBits.JointVersions (v.mixProduct p b (univ.map a) D)
              (v.mixSplit p b (univ.map a) B D) (a.trans b)
              (assignedTest test a) (v.mixMark p b U r) (B.map b) u g l ε := by
  obtain ⟨n,d,L,r,N,hn,hd,hN,H⟩ := split_decoder_versions m t hm ht C ε hc hε
  obtain ⟨U,a,B,hu,hB,hdis,htb⟩ := allocate_split_roles m t n d hmt hn
  refine ⟨n,d,L,r,N,U,a,B,hn,hd,hN,hu,hB,hdis,htb,?_⟩
  intro k hk X _ v δ hw ha
  obtain ⟨test,good,hbad,hgood⟩ := Native.physical_tests v ha
  obtain ⟨z,_⟩ := v.law.support_nonempty
  let _ : Nonempty X := ⟨z.2.1⟩
  obtain ⟨p,hp⟩ := v.has_marginals
  obtain ⟨b⟩ := sample_nonempty hk
  refine ⟨test,good,hbad,hgood,p,hp,fun D hD => ?_⟩
  have hs (i) : a.trans b i ∉ B.map b := by
    intro hi
    exact disjoint_left.mp hdis (mem_map.mpr ⟨i,mem_univ _,rfl⟩) ((mem_map' b).mp hi)
  obtain ⟨u,g,l,h⟩ := H k hk D hD X v hw p hp b U (univ.map a) B (a.trans b)
    (assignedTest test a) (B.map b) hu htb (map_map _ _ _).symm (Subset.refl _) hs
  exact ⟨b,u,g,l,h⟩

set_option synthInstance.maxSize 4096 in
theorem physical_split_decoder (m t : ℕ) (hm : 2 ≤ m) (hmt : m ≤ t) (ht : 3 ≤ t)
    (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (N : ℕ) (U : Finset (Fin n))
      (a : Fin m ↪ Role n d) (B : Finset (Role n d)),
      t ≤ n ∧ 0 < d ∧ 1 < N ∧ U.card = t ∧ B.card = t - m ∧
      Disjoint (univ.map a) B ∧ univ.map a ∪ B = native d U ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X)
        (δ : ℝ), v.setup.Within C → v.Accurate δ →
        ∃ (test : Native.PhysicalTests k X) (good : RecordSpace k X → Bool),
          (v.law.map good false).toReal ≤ δ ∧
          (∀ T : Finset (Fin k), 2 ≤ T.card → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ z, good z = true →
            test T i j (z.2.1,z.2.2.2 T,z.2.2.1 i,z.2.2.1 j) = z.1) ∧
          ∃ p, v.Marginals p ∧ ∀ D ≥ N, ∃ (b : Sample n d k) (u g l : ℕ),
            1 ≤ u ∧ u ≤ g ∧ g ≤ l ∧ l < N ∧
            Replica.TargetBits.Joint (v.mixSplit p b (univ.map a) B D) (a.trans b)
              (assignedTest test a) (v.mixMark p b U r) (B.map b) u g l ε := by
  obtain ⟨n,d,L,r,N,U,a,B,hn,hd,hN,hu,hB,hs,htb,H⟩ :=
    physical_split_decoder_versions m t hm hmt ht C ε hc hε
  refine ⟨n,d,L,r,N,U,a,B,hn,hd,hN,hu,hB,hs,htb,?_⟩
  intro k hk X _ v δ hw ha
  obtain ⟨test,good,hbad,hgood,p,hp,F⟩ := H k hk X v δ hw ha
  refine ⟨test,good,hbad,hgood,p,hp,?_⟩
  intro D hD
  obtain ⟨b,u,g,l,h₁,h₂,h₃,h₄,h₅⟩ := F D hD
  exact ⟨b,u,g,l,h₁,h₂,h₃,h₄,h₅.forget⟩

end UniversalClique.FiniteSetup
