module

public import UniversalClique.TableSearch

/-!
# Comparing public probes with the array given its actual announcement

The rounding and the probe budget are chosen before the number of
ordinary outsiders. For each later bound on that number, the estimate
holds simultaneously for all placements in the bound.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore RelativeEntropy Filter
open scoped Classical

variable {m c N : ℕ} (r : Reservoir) (test : PhysicalTests r.k r.X) (hc : c ≤ r.t)
    (ρ : ℝ → Fin (N+1)) (ε : ℝ)

set_option synthInstance.maxSize 4096 in
def PublicGap {s D : ℕ} (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (hf : Placed s f) (l : ℕ) (j : Fin (N+1) ↪ r.E) (hu : N+1 ≤ r.t) : Prop :=
  let M := multiMarks j hu r.v r.p ρ r.P
  posteriorGap ((channel r.v r.p r.t r.hp r.hP r.hk hs f hf l).refLaw r.v)
    (Native.publicBits f (selectDecoder f test) (Fin.castLE hc))
    (fun y => (vertices M hs f y.1,edges M f y.1))
    (multiAnnouncement j hu r.v r.p ρ hs f l) ≤ 2 * ε

def AtCount (m w : ℕ) : Prop :=
  ∀ {s D : ℕ} (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (hf : Placed s f) (l : ℕ), l ≤ D → N+1 ≤ s → w = m + (2*s + l*m) →
    ∀ (j : Fin (N+1) ↪ r.E) (hu : N+1 ≤ r.t), PublicGap r test hc ρ ε hs f hf l j hu

variable {ι : Type*} (U : Ultrafilter ι) (R : ι → Reservoir)

/-- The three sampling resources may grow at unrelated rates. -/
def Growing : Prop := ∀ n : ℕ, ∀ᶠ i in U,
  n ≤ (R i).R ∧ n ≤ Fintype.card (R i).E ∧ n ≤ (R i).t

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem announcement_gap (hm : 2 ≤ m) (hR : ∀ i, m ≤ (R i).R)
    (hg : Growing U R) (tests : ∀ i, PhysicalTests (R i).k (R i).X)
    (probes : ∀ i, c ≤ (R i).t) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hw : ∀ i, (R i).v.setup.Within C) {M : ℕ} (extra : ι → ℝ → Fin (M+1)) :
    ∃ (N : ℕ) (rounding : ι → ℝ → Fin (N+1)) (π : ι → Fin (N+1) → Fin (M+1)),
      M ≤ N ∧ (∀ i, π i ∘ rounding i = extra i) ∧ ∀ W : ℕ,
      ∀ᶠ i in U, ∀ w ∈ Icc 3 W, AtCount (R i) (tests i) (probes i) (rounding i) ε m w := by
  obtain ⟨N,ρ,π,hN,hπ,h⟩ := public_search U hm R hR tests probes extra hε
  refine ⟨N,ρ,π,hN,hπ,fun W => (eventually_all_finset _).2 ?_⟩
  intro w hw'
  by_cases hmw : m ≤ w
  · obtain ⟨n,d,B,F,r₀,V,a,O,hn,hd,_,hV,hO,hdj,hfull,H⟩ :=
      fine_comparison m w (N+1) c hm (mem_Icc.mp hw').1 hmw C ε hC hε
    let L := n + d*n + O.card + B + Fintype.card (↥F × Fin (N+1))
    filter_upwards [h L,hg (n + d*n + B)] with i hi hi'
    intro s D hs f hf l hl hNs hcount j hu
    have hP := (R i).hP
    have hp : n ≤ Fintype.card (R i).P := by omega
    have hj : Fintype.card (Fin (N+1)) ≤ d*n := by
      have hdn : n ≤ d*n := Nat.le_mul_of_pos_left n hd
      rw [Fintype.card_fin]
      omega
    obtain ⟨e,b,j₀,g,L₀,_,_,_,hL₀,ha,_,_,_,hpub,hr,hgap,_⟩ :=
      H hs f hf hl hcount hp (show d*n ≤ Fintype.card (R i).E by omega) hP (R i).hk
        j hj (by omega) hu (probes i) (R i).v (hw i) (R i).p (R i).hp (ρ i) (tests i)
    let A : Candidate (R i) m := ⟨n,d,s,D,l,L₀,↥F,Fin (N+1),r₀,ρ i,a,O,V,e,b,
      hs,f,hf,ha,hdj,hfull,by omega,hp,hpub⟩
    have hsize : A.size ≤ L := by
      unfold Candidate.size L
      dsimp only [A]
      omega
    let M := multiMarks j hu (R i).v (R i).p (ρ i) (R i).P
    have step := hi A hsize (by exact Nat.le_of_succ_le hNs) j hu hr _
      (fun y => (vertices M hs f y.1,edges M f y.1))
    unfold PublicGap
    rw [two_mul]
    have bound := gap_instances hgap
    have last := step.trans (add_le_add bound (le_refl ε))
    exact gap_instances last
  exact Eventually.of_forall fun i _ _ _ _ _ _ _ _ hcount => (hmw (by omega)).elim

end UniversalClique.Native.Table
