module

public import UniversalClique.TargetBitsLocal

/-!
# Exact conditioning inputs for decoder predictions

The small replica displays and the explicit local arguments of the
two decoder kernels determine one another. The reverse direction uses
the fact that a one-zero decoder entry cannot contain both endpoints.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

variable {V I W X Y J : Type} [Fintype I] {D : ℕ}
  (a : V ↪ I) (dec : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

theorem small_observations (S : Finset I) (hs : S.Nonempty) (d : ℕ) :
    Reads (small (read (D := D) (marks a dec native)) S d)
      (fun z => (publicBits a dec d z,block (read (fun _ => native)) S d z)) := by
  intro x y he
  refine Prod.ext (public_recovers a dec native d x y ?_) ((display_eq _).mpr ?_)
  · intro t ht hz
    refine (display_eq _).mp he true t ⟨⟨ht,fun _ h => ?_⟩,hz.symm ▸ empty_subset _⟩
    exact hs.ne_empty (subset_empty.mp (hz ▸ h))
  intro _ t ht
  have hn := congrArg Prod.fst ((display_eq _).mp he false t ⟨⟨ht.1,by simp⟩,ht.2⟩)
  exact Option.some.inj hn

theorem small_endpoint (S : Finset V) (hS : S.card = 2) (i : V) (hi : i ∈ S) (d : ℕ) :
    Reads (small (read (D := D) (marks a dec native)) (S.map a) d) (site a dec d i) := by
  intro x y he
  refine site_reads a dec native d i x y ((display_eq _).mpr fun b t ht => ?_)
  have hi' := singleton_subset_iff.mpr (mem_map.mpr ⟨i,hi,rfl⟩ : a i ∈ S.map a)
  refine (display_eq _).mp he b t ⟨⟨ht.1,fun _ h => ?_⟩,ht.2.trans hi'⟩
  have hc := card_le_card (h.trans ht.2)
  rw [card_map,hS,card_singleton] at hc
  omega

theorem site_fibres (i : V) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ D) (z w : Space I W X D) :
    let m := read (D := D) (marks a dec native)
    let h := fun y : Space I W X D => (publicBits a dec k y,block (read (fun _ => native)) univ l y)
    small m {a i} k z = small m {a i} k w ↔ localSite a k i (h z) = localSite a k i (h w) := by
  dsimp only
  let m := read (D := D) (marks a dec native)
  have hkD := hk.trans hl
  constructor
  · intro he
    simp only [localSite,restrict_native_eq native hk]
    exact small_observations a dec native _ (singleton_nonempty (a i)) k z w he
  · intro he
    simp only [localSite,restrict_native_eq native hk] at he
    exact site_local m (a i) k z w (site_input_recovers a dec native i k hkD z w he)

theorem pair_fibres (S : Finset V) (hc : S.card = 2) {d k l : ℕ}
    (hd : d ≤ k) (hk : k ≤ l) (hl : l ≤ D) (z w : Space I W X D) :
    let m := read (D := D) (marks a dec native)
    let h := fun y : Space I W X D => ((fun i => site a dec d i y),publicBits a dec k y,
      block (read (fun _ => native)) univ l y)
    small m (S.map a) d z = small m (S.map a) d w ↔
      localPair a d k S (h z) = localPair a d k S (h w) := by
  dsimp only
  have hkD := hk.trans hl
  have hdD := hd.trans hkD
  constructor
  · intro he
    simp only [localPair,restrict_native_eq native (hd.trans hk),
      restrict_public_eq a dec hd hkD]
    have hn : (S.map a).Nonempty := card_pos.mp (by rw [card_map,hc]; omega)
    have h₀ := small_observations a dec native _ hn d z w he
    simp only [Prod.mk.injEq] at h₀ ⊢
    refine ⟨h₀.1,h₀.2,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi,small_endpoint a dec native _ hc i hi d z w he]
    simp [hi]
  intro he
  simp only [localPair,restrict_native_eq native (hd.trans hk),
    restrict_public_eq a dec hd hkD,Prod.mk.injEq] at he
  refine pair_input a dec native _ hc d d le_rfl hdD z w ?_
  refine pair_input_recovers a dec native _ d d hdD z w he.1 he.2.1 _ _ ?_
  intro i hi
  simpa only [ite_eq_left hi,Option.some.injEq] using congrFun he.2.2 i

variable [Fintype V] [Fintype J] [Fintype W] [Fintype X] [Fintype Y]

set_option synthInstance.maxSize 4096 in
def LocalVersions (ρ p : Space I W X D → ℝ) (a : V ↪ I) (dec : V → V → W → X → X → Bool)
    (native : W → (I → Option X) → Y) (s : J → Finset V) (x : J → Space I W X D → Bool)
    (d k l : ℕ) (ε : ℝ) : Prop :=
  Calibrated ρ p (fun z => (publicBits a dec k z,block (read (fun _ => native)) univ l z))
    (site a dec d) x (localSite a k) (fun j => localPair a d k (s j)) ε

set_option synthInstance.maxSize 4096 in
theorem local_versions_of_window (ρ p : Space I W X D → ℝ) (s : J → Finset V)
    (x : J → Space I W X D → Bool) {d k l : ℕ} {ε : ℝ} (hd : d ≤ k) (hk : k ≤ l)
    (hl : l ≤ D) (hc : ∀ j, (s j).card = 2)
    (h : PredictedWindow ρ p (read (marks a dec native)) a s x (site a dec d) d k l ε) :
    LocalVersions ρ p a dec native s x d k l ε := by
  exact (recode_predictions a dec native ρ p s x hd hk hl h).calibrate
    (fun i z w => (site_fibres a dec native i hk hl z w).mp)
    (fun i z w => (site_fibres a dec native i hk hl z w).mpr)
    (fun j z w => (pair_fibres a dec native _ (hc j) hd hk hl z w).mp)
    (fun j z w => (pair_fibres a dec native _ (hc j) hd hk hl z w).mpr)

end UniversalClique.Replica.TargetBits
