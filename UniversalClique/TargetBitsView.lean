module

public import UniversalClique.TargetBits

/-!
# Recovering the local pair predictor from two site outputs

A decoder mark in a pair's small view has either no zero key or
exactly one. In the second case, the mark can use a public decoder
probe or either orientation of a site bit at the retained endpoint.
Native marks are taken directly from the restriction of the base.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

variable {V I W X Y : Type} [Fintype I] {D : ℕ} (a : V ↪ I) (dec : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

/-- A positive or one-zero mark can be reconstructed without seeing the
message or any raw key. Only site outputs at addresses actually using
a zero key are needed. -/
theorem mark_recovers (d : ℕ) (hd : d ≤ D) (t : Address I D) (ht : Old d t)
    (hn : (zeros t).card ≤ 1) (x y : Space I W X D)
    (hpub : publicBits a dec d x = publicBits a dec d y)
    (hs : ∀ i, a i ∈ zeros t → site a dec d i x = site a dec d i y) :
    read (marks a dec native) true t x = read (marks a dec native) true t y := by
  refine Prod.ext rfl ?_
  funext i j
  by_cases hij : i = j
  · simp [read,marks,hij]
  have hji := Ne.symm hij
  rcases hi : t (a i) with _|(_|r)
  · simp [read,marks,hij,hi]
  · rcases hj : t (a j) with _|(_|s)
    · simp [read,marks,hij,hj]
    · have h₁ := (mem_zeros _).mpr hi
      have h₂ := (mem_zeros _).mpr hj
      exact (hij (a.injective (card_le_one.mp hn _ h₁ _ h₂))).elim
    have h := congrFun (congrFun (hs i ((mem_zeros _).mpr hi)) j) ⟨s,ht _ _ hj⟩
    simp only [site,dite_eq_left hd,ite_eq_right hij,Option.some.injEq] at h
    simp only [read,marks,ite_true,ite_eq_right hij,hi,hj,Option.map_some,Option.bind_some]
    exact congrArg some (congrArg Prod.fst h)
  rcases hj : t (a j) with _|(_|s)
  · simp [read,marks,hij,hj]
  · have h := congrFun (congrFun (hs j ((mem_zeros _).mpr hj)) i) ⟨r,ht _ _ hi⟩
    simp only [site,dite_eq_left hd,ite_eq_right hji,Option.some.injEq] at h
    simp only [read,marks,ite_true,ite_eq_right hij,hi,hj,Option.map_some,Option.bind_some]
    exact congrArg some (congrArg Prod.snd h)
  have h := congrFun (congrFun (congrFun (congrFun hpub i) j) ⟨r,ht _ _ hi⟩) ⟨s,ht _ _ hj⟩
  simp only [publicBits,dite_eq_left hd,ite_eq_right hij] at h
  simp only [read,marks,ite_true,ite_eq_right hij,hi,hj,Option.map_some,Option.bind_some]
  exact h

theorem pair_input (S : Finset V) (hS : S.card = 2) (d k : ℕ) (hd : d ≤ k) (hk : k ≤ D) :
    let m := read (D := D) (marks a dec native)
    Reads (fun z => targetPairInput a S d ((fun i => site a dec d i z),base m k z))
      (small m (S.map a) d) := by
  intro m x y h
  have hb : ∀ b t, Old d t → zeros t ⊆ S.map a → (b = true → zeros t = ∅) →
      m b t x = m b t y := by
    intro b t ht hz h0
    have hh := congrFun (congrFun (congrArg Prod.snd h) b) t
    have hr : Old d t ∧ zeros t ⊆ S.map a := ⟨ht,hz⟩
    have hs : Old k t ∧ (b = true → zeros t = ∅) := ⟨old_mono hd ht,h0⟩
    simpa only [targetPairInput,ite_eq_left hr,base,display,ite_eq_left hs,Option.some.injEq] using hh
  have hp : publicBits a dec d x = publicBits a dec d y := by
    refine public_recovers a dec native d x y fun t ht hz => ?_
    exact hb _ _ ht (hz.symm ▸ empty_subset _) (fun _ => hz)
  apply (display_eq _).mpr
  intro b t ht
  by_cases h0 : b = true → zeros t = ∅
  · exact hb _ _ ht.1.1 ht.2 h0
  push Not at h0
  obtain ⟨rfl,_⟩ := h0
  have hn := card_lt_card (show zeros t ⊂ S.map a from ⟨ht.2,ht.1.2 rfl⟩)
  rw [card_map,hS] at hn
  refine mark_recovers a dec native d (hd.trans hk) t ht.1.1 (by omega) x y hp ?_
  intro i hi
  have hi' : i ∈ S := (mem_map' a).mp (ht.2 hi)
  simpa only [targetPairInput,ite_eq_left hi',Option.some.injEq] using
    congrFun (congrArg Prod.fst h) i

end UniversalClique.Replica.TargetBits
