module

public import UniversalClique.TableFineInput
public import UniversalClique.TableModel

/-!
# Testing both local searches on the same fine split

After fixing a bound on the outside count, the same fine experiment
gives the reference estimate and both actual-branch drift bounds.
Only the coarse layouts remain free. They can be fitted to the
sampled array without changing the fine experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteSetup Replica TargetBits FiniteScore Filter
open scoped Classical

variable {m c d N s D : ℕ} {r : Reservoir} (test : PhysicalTests r.k r.X)
    (A B : Candidate r m) (τ ε : ℝ)

/-- A comparison against all placements of a later bounded competitor. -/
def Stable (c K : ℕ) : Prop :=
  ∀ T : Candidate r m, T.size ≤ K → ∀ {D : ℕ} (f : Slots m D ↪ Slots 1 r.R)
    e e', A.Fits f e → T.Fits f e' →
    DriftBound f r.v r.p r.hp r.hP r.hk (fun i : Pairs m => targetPairBit f test i.val)
      (fun i => A.observe test f e (endpoints i))
      (fun i => T.observe test f e' (endpoints i)) τ ε ∧
    ∀ b, B.Fits f b →
    DriftBound f r.v r.p r.hp r.hP r.hk (bothBits f test c)
      (fun i => B.observe test f b {i}) (fun i => T.observe test f e' {i}) τ ε

set_option synthInstance.maxSize 4096 in
def Matched (c d : ℕ) (ρ : ℝ → Fin (N+1)) (ι : Fin (N+1) ↪ r.E)
    (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R) (l : ℕ) : Prop :=
  ∃ (n h : ℕ) (F : Finset ℝ) (ρ₀ : ℝ → ↥F) (U : Finset (Fin n))
    (a : Fin m ↪ Role n h) (O : Finset (Role n h)) (e : Layout n h r.R r.P r.E)
    (b : FiniteScore.Sample n h r.k) (j g L : ℕ),
    let mark := fun w x => (r.v.mixMark r.p b U ρ₀ w x,r.v.mixMark r.p b U ρ w x)
    max (N+1) d < j ∧ j ≤ g ∧ g ≤ L ∧ L ≤ r.t ∧
    (∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2) ∧
    Positions r.k e U hs f l a O ∧
    (∀ q : Selection r.P r.E r.k r.R, O.map (restrictSample e q) = outsiders hs f l q) ∧
    (∃ σ : Fin (N+1) ↪ Fin h × Fin n, ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample e q (.inr (σ i)) = q.1 (.inr (ι i))) ∧
    JointVersions (r.v.mixProduct r.p b (univ.map a) (r.t+1))
      (r.v.mixSplit r.p b (univ.map a) O (r.t+1)) (a.trans b) (assignedTest test a) mark
      (O.map b) j g L ε ∧
    ∀ eA eB, A.Fits f eA → B.Fits f eB →
      DriftBound f r.v r.p r.hp r.hP r.hk (fun i : Pairs m => targetPairBit f test i.val)
        (fun i => A.observe test f eA (endpoints i))
        (pairView f a e b test mark j g L) τ ε ∧
      DriftBound f r.v r.p r.hp r.hP r.hk (twoWay f a e b test c)
        (fun i => B.observe test f eB {i}) (siteView f a e b test mark g L) τ ε

private theorem restrict_drift {J G H V W : Type} [Fintype G]
    {f : Slots m D ↪ Slots 1 r.R} {x : J → r.Target f → G} {h : J → r.Target f → H}
    {v : J → r.Target f → V} {w : J → r.Target f → W}
    (hvw : ∀ i, Reads (v i) (w i))
    (hd : DriftBound f r.v r.p r.hp r.hP r.hk x h v τ ε) :
    DriftBound f r.v r.p r.hp r.hP r.hk x h w τ ε := by
  intro L l g q hl hu
  exact hd L l g q hl (fun i z y e => hu i z y (hvw i z y e))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 850000 in
theorem matched_counts {α : Type*} (U : Ultrafilter α) (R : α → Reservoir)
    (hm : 2 ≤ m) (hg : Growing U R)
    (tests : ∀ i, PhysicalTests (R i).k (R i).X)
    (symm : ∀ i, SymmetricTests (tests i)) (hcd : c ≤ d)
    (A B : ∀ i, Candidate (R i) m) {C : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hw : ∀ i, (R i).v.setup.Within C)
    (hstable : ∀ K, ∀ᶠ i in U, Stable (tests i) (A i) (B i) τ ε c K)
    (ρ : α → ℝ → Fin (N+1)) (Q : ℕ) :
    ∀ᶠ i in U, ∀ w ∈ Icc 3 (m+2*Q), ∀ {s D : ℕ} (hs : s ≤ (R i).R)
      (f : Slots m D ↪ Slots 1 (R i).R), Placed s f → ∀ l, l ≤ D →
      N+1 ≤ s → w = m + (2*s + l*m) → ∀ ι : Fin (N+1) ↪ (R i).E,
      Matched (tests i) (A i) (B i) τ ε c d (ρ i) ι hs f l := by
  refine (eventually_all_finset _).2 ?_
  intro w hw'
  by_cases hmw : m ≤ w
  · obtain ⟨n,h,H,F,ρ₀,V,a,O,hn,hh,hH,hV,hO,hdj,hfull,hfine⟩ :=
      fine_comparison m w (N+1) d hm (mem_Icc.mp hw').1 hmw C ε hC hε
    let K := n + h*n + O.card + H + Fintype.card (↥F × Fin (N+1))
    filter_upwards [hstable K,hg (n+h*n+H)] with i hi hres
    intro s D hs f hf l hl hNs hcount ι
    have hP := (R i).hP
    have hp : n ≤ Fintype.card (R i).P := by omega
    have haddr : Fintype.card (Fin (N+1)) ≤ h*n := by
      have hdn := Nat.le_mul_of_pos_left n hh
      rw [Fintype.card_fin]
      omega
    obtain ⟨e,b,j,g,L,hj,hjg,hgL,hLH,ha,pos,ho,hσ,_,_,_,joint⟩ :=
      hfine (t := (R i).t) hs f hf hl hcount hp (show h*n ≤ Fintype.card (R i).E by omega)
        hP (R i).hk ι haddr (by omega) (by omega) (by omega)
        (R i).v (hw i) (R i).p (R i).hp (ρ i) (tests i)
    have ht : L ≤ (R i).t := by omega
    obtain ⟨T,eT,hsize,hfit,hsite,hpair⟩ :=
      fine_input (R i) f a e b (tests i) V ρ₀ (ρ i) hs hf l O hdj hfull (by omega)
        hp ha ho hjg hgL ht
    refine ⟨n,h,F,ρ₀,V,a,O,e,b,j,g,L,hj,hjg,hgL,ht,ha,pos,ho,hσ,joint,?_⟩
    intro eA eB hA hB
    obtain ⟨hp',hs'⟩ := hi T (by unfold K; omega) f eA eT hA hfit
    refine ⟨restrict_drift τ ε hpair hp',?_⟩
    have he : twoWay (t := (R i).t) f a e b (tests i) c = bothBits f (tests i) c :=
      funext (twoWay_eq f a e b (tests i) ha (symm i) (by omega))
    rw [he]
    exact restrict_drift τ ε hsite (hs' eB hB)
  exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ he => (hmw (by omega)).elim

end UniversalClique.Native.Table
