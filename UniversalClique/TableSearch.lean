module

public import UniversalClique.TableChoice

/-!
# Public prediction for changing target slots

Search over movable observations, with the physical test table and
decoder depth fixed. A later array only needs room for the chosen
encoding. Its slot placement and outside set can both change.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore RelativeEntropy Filter
open scoped Classical

namespace Candidate

variable {r : Reservoir} {m c N : ℕ} (A : Candidate r m)
    (test : PhysicalTests r.k r.X) (hc : c ≤ r.t)

def announcement {u : ℕ} {B W : Type} [Inhabited W] (ι : B ↪ r.E)
    (hu : u ≤ r.t) (ρ : ℝ → W) : r.Draw → Announcement m A.D A.s (MultiMark B u W) :=
  multiAnnouncement ι hu r.v r.p ρ A.hs A.f A.l

theorem score_move (ha : A.size ≤ N) {W : Type} [Inhabited W]
    (ρ : ℝ → W) (π₁ : W → A.Y) (π₂ : W → A.Z)
    (h₁ : π₁ ∘ ρ = A.r₁) (h₂ : π₂ ∘ ρ = A.r₂)
    (C : Candidate r m) (hs : N ≤ C.s) (ι : Fin (N+1) ↪ r.E)
    (hu : N+1 ≤ r.t) (y : PublicBits m c) :
    A.score test hc y ≤
      energy C.view.law (atom (C.probes test hc) y) (C.announcement ι hu ρ) := by
  unfold size at ha
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin A.d × Fin A.n) ≤ Fintype.card (Fin (N+1)) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
  obtain ⟨e',hr,hm⟩ := transport_short A.e A.b A.O r.v r.p r.hp r.hP r.hk
    A.hs A.f A.hf A.l A.a A.U test A.r₁ A.r₂ hc A.ha A.hdj A.full A.hu A.hn
    C.hs C.f C.hf C.l (by omega) σ ι hu (show A.L ≤ N+1 by omega)
    ρ π₁ π₂ h₁ h₂ A.visible
  let H := panel (t := r.t) e' A.b (fun w x =>
    (r.v.mixMark r.p A.b A.U A.r₁ w x,r.v.mixMark r.p A.b A.U A.r₂ w x)) A.O A.L
  have he : A.score test hc y = energy C.view.law (atom (C.probes test hc) y) H :=
    posterior_energy_eq A.view.law C.view.law (A.probes test hc) (C.probes test hc)
      A.view.h H hm y
  change Reads (C.announcement ι hu ρ) H at hr
  rw [he,← sub_nonneg,← step _ _ _ _ C.view.nn hr]
  exact sum_nonneg fun z _ => mul_nonneg (C.view.nn z) (sq_nonneg _)

end Candidate

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem public_search {ι : Type*} (U : Ultrafilter ι) {m c : ℕ} (hm : 2 ≤ m)
    (r : ι → Reservoir) (hR : ∀ i, m ≤ (r i).R)
    (test : ∀ i, PhysicalTests (r i).k (r i).X) (hc : ∀ i, c ≤ (r i).t)
    {M₀ : ℕ} (extra : ι → ℝ → Fin (M₀+1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (ρ : ι → ℝ → Fin (N+1)) (π : ι → Fin (N+1) → Fin (M₀+1)),
      M₀ ≤ N ∧ (∀ i, π i ∘ ρ i = extra i) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ C : Candidate (r i) m, C.size ≤ L → N ≤ C.s →
      ∀ (j : Fin (N+1) ↪ (r i).E) (hu : N+1 ≤ (r i).t),
        let K := C.announcement j hu (ρ i)
        Reads C.view.h K → ∀ (Y : Type) [Fintype Y] (x : (r i).Draw → Y),
        posteriorGap C.view.law (C.probes (test i) (hc i)) x K ≤
          posteriorGap C.view.law (C.probes (test i) (hc i)) x C.view.h + ε := by
  let M := (Fintype.card (PublicBits m c) : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  let η := ε / (M+1)
  have hη : 0 < η := by unfold η; positivity
  choose seed hseed using fun i => Candidate.initial (r i) hm (hR i)
  obtain ⟨J,A,ha,h⟩ := prediction_limit U (fun _ a => a.size) seed hseed
    (fun i a => a.score (test i) (hc i)) (fun i a => a.bounds (test i) (hc i)) hη
  let N := J * (M₀+1) + M₀ + J
  have ha' (i) : (A i).size ≤ N := (ha i).trans (Nat.le_add_left _ _)
  choose ρ π₁ π₂ π h₁ h₂ hπ using fun i =>
    (A i).encode (ha i) (show J * (M₀+1) ≤ N by unfold N; omega) (extra i)
  refine ⟨N,ρ,π,by unfold N; omega,hπ,fun L => ?_⟩
  filter_upwards [h L] with i hi
  intro C hL hs j hu K hr Y _ x
  have hk := (A i).score_move (test i) (hc i) (ha' i) (ρ i) (π₁ i) (π₂ i)
    (h₁ i) (h₂ i) C hs j hu
  have hm' (y) : (A i).score (test i) (hc i) y ≤ C.score (test i) (hc i) y := by
    refine (hk y).trans ?_
    unfold Candidate.score
    rw [← sub_nonneg,← step _ _ _ _ C.view.nn hr]
    exact sum_nonneg fun z _ => mul_nonneg (C.view.nn z) (sq_nonneg _)
  have he (y) : Real.sqrt (C.score (test i) (hc i) y -
      energy C.view.law (atom (C.probes (test i) (hc i)) y) K) ≤ η :=
    (Real.sqrt_le_sqrt (sub_le_sub le_rfl (hk y))).trans (hi C hL hm' y)
  refine (posterior_coarse C.view.law (C.probes (test i) (hc i)) x K C.view.h _ η
    C.view.nn C.view.norm hr he le_rfl).trans (add_le_add le_rfl ?_)
  have ht : (M + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
  change M * η / 2 ≤ ε
  linarith only [ht,hη,hε]

end UniversalClique.Native.Table
