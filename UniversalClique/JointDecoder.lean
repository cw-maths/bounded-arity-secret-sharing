module

public import UniversalClique.HiddenDecoder
public import UniversalClique.HiddenPosterior
public import UniversalClique.TargetVersions

/-!
# Both comparisons of (7) at common depths

The public decoder probes and the more detailed native panel are
retained together. The native panel has depth l. The public probes
only use k rows, and the one-zero bits only d. Choosing l after k
lets the public probes have a fixed alphabet in the last swap.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

abbrev Pairs (m : ℕ) := {z : Fin m × Fin m // z.1 < z.2}

def endpoints {m : ℕ} (i : Pairs m) : Finset (Fin m) := {i.val.1,i.val.2}

theorem endpoints_card {m : ℕ} (i : Pairs m) : (endpoints i).card = 2 :=
  card_pair i.property.ne

theorem endpoints_injective (m : ℕ) : Function.Injective (endpoints (m := m)) := by
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨s,t⟩,hst⟩ h
  change i < j at hij
  change s < t at hst
  change ({i,j} : Finset (Fin m)) = {s,t} at h
  have hi : i ∈ ({s,t} : Finset (Fin m)) := h ▸ (show i ∈ ({i,j} : Finset (Fin m)) by simp)
  have hj : j ∈ ({s,t} : Finset (Fin m)) := h ▸ (show j ∈ ({i,j} : Finset (Fin m)) by simp)
  simp only [mem_insert,mem_singleton] at hi hj
  exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

variable {I W X Y : Type} [Fintype I] [Fintype W] [Fintype X] [Fintype Y] {m D : ℕ}

set_option synthInstance.maxSize 4096 in
/-- The first comparison uses the true marginals, the second keeps their joint law. -/
def JointOn {V J : Type} [Fintype V] [Fintype J] (s : J → Finset V) (i j : J → V) (q : Space I W X D → ℝ) (a : V ↪ I)
    (dec : V → V → W → X → X → Bool) (native : W → (I → Option X) → Y)
    (S : Finset I) (d k l : ℕ) (ε : ℝ) : Prop :=
  let h := read (D := D) (fun _ => native)
  posteriorGap q (publicBits a dec k) (block h univ l) (block h S l) ≤ ε ∧
  LocalLaw q a dec native s (fun u => pair a dec (i u) (j u)) d k l ε

set_option synthInstance.maxSize 4096 in
/-- The joint estimate with the source of the kernels specified. -/
def JointVersionsOn {V J : Type} [Fintype V] [Fintype J] (s : J → Finset V) (i j : J → V) (ρ q : Space I W X D → ℝ) (a : V ↪ I)
    (dec : V → V → W → X → X → Bool) (native : W → (I → Option X) → Y)
    (S : Finset I) (d k l : ℕ) (ε : ℝ) : Prop :=
  let h := read (D := D) (fun _ => native)
  posteriorGap q (publicBits a dec k) (block h univ l) (block h S l) ≤ ε ∧
  LocalVersions ρ q a dec native s (fun u => pair a dec (i u) (j u)) d k l ε

set_option synthInstance.maxSize 4096 in
theorem joint_versions_on (V J : Type) [Fintype V] [Fintype J] (s : J → Finset V) (i j : J → V)
    (hc : ∀ u, (s u).card = 2) (hinj : Function.Injective s)
    (hi : ∀ u, i u ∈ s u) (hj : ∀ u, j u ∈ s u) (hne : ∀ u, i u ≠ j u) (e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [Fintype W] [Fintype X]
      [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ) (native : W → (I → Option X) → Y)
      (a : V ↪ I) (dec : V → V → W → X → X → Bool) (S : Finset I)
      (R L q : Space I W X D → ℝ),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → (∀ i, a i ∉ S) → (∀ z, 0 ≤ q z) →
      VisibleInput S e R → Reads (block (read (fun _ => native)) univ e) L →
      (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, 0 ≤ L z ∧ L z ≤ C) →
      (∑ z, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      ∃ d k l : ℕ, e ≤ d ∧ d ≤ k ∧ k ≤ l ∧ l < N ∧
        JointVersionsOn s i j (product r p) q a dec native S d k l ε := by
  choose jump hjump search using fun k =>
    hidden_posterior (Public V k) k C (ε/3) hC.le (by positivity)
  obtain ⟨N,hN,H⟩ := predicted_hidden_decoder V J Bool (Site V) e C ε hC hε jump hjump
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p native a dec S R L q hr hr1 hp hp1 ha hq hR hL hu hb herr
  let x := fun u : J => pair (D := D) a dec (i u) (j u)
  obtain ⟨d,k,hed,hdk,hkn,hw⟩ := H D hD I W X (Mark V Y) r p (marks a dec native)
    S R L q a s x (site a dec) hr hr1 hp hp1 (ignores a dec native S ha) hR
    (fun z z' he => hL _ _ (native_reads a dec native e z z' he)) hu
    (fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2) herr
    hc hinj
    (fun u => pair_reads a dec native (s u) (i u) (j u) (hi u) (hj u) (hne u) e)
    (site_reads a dec native)
    (fun i d k _ hd hk => pair_input a dec native (s i) (hc i) d k hd hk)
  have hek := hed.trans hdk
  obtain ⟨l,hkl,hl,hs⟩ := search k D (hkn.trans hD) I W X Y r p (fun _ => native) S
    R L q (publicBits a dec k) (ε/3) hr hr1 hp hp1 hq
    (fun z z' he => hR _ _ (block_refines _ _ hek z z' he))
    (public_visible a dec S k)
    (fun z z' he => hL _ _ (block_refines _ _ hek z z' he)) hu hb herr
  refine ⟨d,k,l.val,hed,hdk,hkl,hl.trans_le hkn,?_,
    local_versions_of_window a dec native (product r p) q s x
    hdk hkl l.isLt.le hc (hw l.val hkl hl)⟩
  exact (hs _ (block (read (fun _ => native)) univ l.val) (fun _ _ h => h)).trans_eq (by ring)

set_option synthInstance.maxSize 4096 in
theorem joint_on (V J : Type) [Fintype V] [Fintype J] (s : J → Finset V) (i j : J → V)
    (hc : ∀ u, (s u).card = 2) (hinj : Function.Injective s)
    (hi : ∀ u, i u ∈ s u) (hj : ∀ u, j u ∈ s u) (hne : ∀ u, i u ≠ j u) (e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [Fintype W] [Fintype X]
      [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ) (native : W → (I → Option X) → Y)
      (a : V ↪ I) (dec : V → V → W → X → X → Bool) (S : Finset I)
      (R L q : Space I W X D → ℝ),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → (∀ i, a i ∉ S) → (∀ z, 0 ≤ q z) →
      VisibleInput S e R → Reads (block (read (fun _ => native)) univ e) L →
      (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, 0 ≤ L z ∧ L z ≤ C) →
      (∑ z, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      ∃ d k l : ℕ, e ≤ d ∧ d ≤ k ∧ k ≤ l ∧ l < N ∧ JointOn s i j q a dec native S d k l ε := by
  obtain ⟨N,hN,H⟩ := joint_versions_on V J s i j hc hinj hi hj hne e C ε hC hε
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p native a dec S R L q hr hr1 hp hp1 ha hq hR hL hu hb herr
  obtain ⟨d,k,l,hd,hk,hl,hN',h₁,h₂⟩ :=
    H D hD I W X Y r p native a dec S R L q hr hr1 hp hp1 ha hq hR hL hu hb herr
  exact ⟨d,k,l,hd,hk,hl,hN',h₁,Calibrated.forget h₂⟩

set_option synthInstance.maxSize 4096 in
def Joint (q : Space I W X D → ℝ) (a : Fin m ↪ I)
    (dec : Fin m → Fin m → W → X → X → Bool) (native : W → (I → Option X) → Y)
    (S : Finset I) (d k l : ℕ) (ε : ℝ) : Prop :=
  JointOn endpoints (fun i => i.val.1) (fun i => i.val.2) q a dec native S d k l ε

set_option synthInstance.maxSize 4096 in
def JointVersions (ρ q : Space I W X D → ℝ) (a : Fin m ↪ I)
    (dec : Fin m → Fin m → W → X → X → Bool) (native : W → (I → Option X) → Y)
    (S : Finset I) (d k l : ℕ) (ε : ℝ) : Prop :=
  JointVersionsOn endpoints (fun i => i.val.1) (fun i => i.val.2) ρ q a dec native S d k l ε

set_option synthInstance.maxSize 4096 in
theorem JointVersionsOn.forget {V J : Type} [Fintype V] [Fintype J]
    {s : J → Finset V} {i j : J → V} {ρ q : Space I W X D → ℝ} {a : V ↪ I}
    {dec : V → V → W → X → X → Bool} {native : W → (I → Option X) → Y}
    {S : Finset I} {d k l : ℕ} {ε : ℝ}
    (h : JointVersionsOn s i j ρ q a dec native S d k l ε) :
    JointOn s i j q a dec native S d k l ε := by
  obtain ⟨h₁,h₂⟩ := h
  exact ⟨h₁,Calibrated.forget h₂⟩

set_option synthInstance.maxSize 4096 in
theorem JointVersions.forget {ρ q : Space I W X D → ℝ} {a : Fin m ↪ I}
    {dec : Fin m → Fin m → W → X → X → Bool} {native : W → (I → Option X) → Y}
    {S : Finset I} {d k l : ℕ} {ε : ℝ}
    (h : JointVersions ρ q a dec native S d k l ε) : Joint q a dec native S d k l ε :=
  JointVersionsOn.forget h

set_option synthInstance.maxSize 4096 in
theorem joint_decoder_versions (m e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [Fintype W] [Fintype X]
      [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ) (native : W → (I → Option X) → Y)
      (a : Fin m ↪ I) (dec : Fin m → Fin m → W → X → X → Bool) (S : Finset I)
      (R L q : Space I W X D → ℝ) (inst : Fintype (Space I W X D)),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → (∀ i, a i ∉ S) → (∀ z, 0 ≤ q z) →
      VisibleInput S e R → Reads (block (read (fun _ => native)) univ e) L →
      (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, 0 ≤ L z ∧ L z ≤ C) →
      (∑ z ∈ @univ _ inst, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      ∃ d k l : ℕ, e ≤ d ∧ d ≤ k ∧ k ≤ l ∧ l < N ∧ JointVersions (product r p) q a dec native S d k l ε := by
  obtain ⟨N,hN,H⟩ := joint_versions_on (Fin m) (Pairs m) endpoints (fun i => i.val.1) (fun i => i.val.2)
    endpoints_card (endpoints_injective m) (fun i => by simp [endpoints])
    (fun i => by simp [endpoints]) (fun i => i.property.ne) e C ε hC hε
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p native a dec S R L q
  let orig := (inferInstance : Fintype (Space I W X D))
  intro inst
  rw [Subsingleton.elim inst orig]
  exact H D hD I W X Y r p native a dec S R L q
set_option synthInstance.maxSize 4096 in
theorem joint_decoder (m e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [Fintype W] [Fintype X]
      [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ) (native : W → (I → Option X) → Y)
      (a : Fin m ↪ I) (dec : Fin m → Fin m → W → X → X → Bool) (S : Finset I)
      (R L q : Space I W X D → ℝ) (inst : Fintype (Space I W X D)),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → (∀ i, a i ∉ S) → (∀ z, 0 ≤ q z) →
      VisibleInput S e R → Reads (block (read (fun _ => native)) univ e) L →
      (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, 0 ≤ L z ∧ L z ≤ C) →
      (∑ z ∈ @univ _ inst, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      ∃ d k l : ℕ, e ≤ d ∧ d ≤ k ∧ k ≤ l ∧ l < N ∧ Joint q a dec native S d k l ε := by
  obtain ⟨N,hN,H⟩ := joint_on (Fin m) (Pairs m) endpoints (fun i => i.val.1) (fun i => i.val.2)
    endpoints_card (endpoints_injective m) (fun i => by simp [endpoints])
    (fun i => by simp [endpoints]) (fun i => i.property.ne) e C ε hC hε
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p native a dec S R L q
  let orig := (inferInstance : Fintype (Space I W X D))
  intro inst
  rw [Subsingleton.elim inst orig]
  exact H D hD I W X Y r p native a dec S R L q

end UniversalClique.Replica.TargetBits
