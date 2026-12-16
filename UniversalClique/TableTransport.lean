module

public import UniversalClique.TablePublicLaw

/-!
# Moving a selected public display to a later array

The two coordinate projections of the array rounding recover both
components of the short mark. The placement may change the targets
and the set of real outsiders. The short display and the positive
decoder list retain their joint law under the new split reference.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica RelativeEntropy
open scoped Classical

variable {n d k R s m D L c t : ℕ} {P E X Y Z W B : Type}
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (O : Finset (Role n d))
    (r : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (r' : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Z)

theorem pair_reads :
    Reads (fun y => (Table.panel (t := t) e b r O L y,Table.panel e b r' O L y))
      (Table.panel e b (fun z x => (r z x,r' z x)) O L) := by
  intro y y' h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact (display_eq _).mpr fun f a ha => Prod.ext ((display_eq _).mp h₁ f a ha)
    ((display_eq _).mp h₂ f a ha)

variable [Fintype X] [Fintype P] [Fintype E]
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (hp : v.Marginals p) (hP : 2 * (R+1) ≤ Fintype.card P)
    (hk : Fintype.card P + Fintype.card E ≤ k)
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f) (l : ℕ)
    (a : Fin m ↪ Role n d) (U : Finset (Fin n)) (test : PhysicalTests k X)

local notation "law" => OutsideChannel.refLaw (channel v p t hp hP hk hs f hf l) v

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 500000 in
theorem transport_short {s' D' u : ℕ} [Inhabited W]
    (r₁ : ℝ → Y) (r₂ : ℝ → Z) (hc : c ≤ t)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (hdj : Disjoint (univ.map a) O) (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (hU : 2 ≤ U.card) (hn : n ≤ Fintype.card P)
    (hs' : s' ≤ R) (f' : Slots m D' ↪ Slots 1 R) (hf' : Placed s' f') (l' : ℕ)
    (hO : O.card ≤ 2*s') (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) (hu : u ≤ t) (hL : L ≤ u)
    (ρ : ℝ → W) (π₁ : W → Y) (π₂ : W → Z) (h₁ : π₁ ∘ ρ = r₁) (h₂ : π₂ ∘ ρ = r₂) :
    let mark := fun z x => (v.mixMark p b U r₁ z x,v.mixMark p b U r₂ z x)
    let H := Table.panel (t := t) e b mark O L
    PublicOn hs f l H →
    ∃ e' : Layout n d R P E,
      let H' := Table.panel (t := t) e' b mark O L
      Reads (multiAnnouncement (P := P) ι hu v p ρ hs' f' l') H' ∧
      marginal law (fun y => (Native.publicBits f (selectDecoder f test) (Fin.castLE hc) y,H y)) =
        marginal ((channel v p t hp hP hk hs' f' hf' l').refLaw v)
          (fun y => (Native.publicBits f' (selectDecoder f' test) (Fin.castLE hc) y,H' y)) := by
  intro mark H hv
  obtain ⟨e',ha',_,hr⟩ := short_public (k := k) hs' f' hf' a O U hdj hfull hO hn hU σ ι
  have hr₁ := (hr l' hu hL b v p ρ π₁).2
  have hr₂ := (hr l' hu hL b v p ρ π₂).2
  rw [h₁] at hr₁
  rw [h₂] at hr₂
  let H' := Table.panel (t := t) e' b mark O L
  have hread : Reads (multiAnnouncement (P := P) ι hu v p ρ hs' f' l') H' :=
    fun y y' hy => pair_reads e' b O (v.mixMark p b U r₁) (v.mixMark p b U r₂) y y'
      (Prod.ext (hr₁ y y' hy) (hr₂ y y' hy))
  have hv' := (multi_public (P := P) ι hu v p ρ hs' f' l').of_reads hread
  refine ⟨e',hread,?_⟩
  exact (public_pair_mass v p b hs f l e hp hP hk hf a O test mark hc ha hv).trans
    (public_pair_mass v p b hs' f' l' e' hp hP hk hf' a O test mark hc ha' hv').symm

end UniversalClique.Native.Table
