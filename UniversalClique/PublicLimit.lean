module

public import UniversalClique.PublicOverlap
public import UniversalClique.PredictionLimit
public import UniversalClique.PosteriorCoarseDepth
public import UniversalClique.NativeDecoderProbes

/-!
# Public decoder prediction before choosing the outside set

The menu may include different physical layouts, outside counts,
roundings and public observations. The estimate pays for coarsening
the public observation once, uniformly over the native output.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore RelativeEntropy Filter
open scoped Classical

theorem PublicOn.of_reads {k n d D R t : ℕ} {P E X A B : Type}
    {hd : d ≤ R} {f : Slots n D ↪ Slots 1 R} {l : ℕ}
    {H : Experiment k t R X P E × X → A} {K : Experiment k t R X P E × X → B}
    (h : PublicOn hd f l H) (hr : Reads H K) : PublicOn hd f l K := by
  obtain ⟨F,rfl⟩ := h
  refine ⟨fun j x w => K (fromOutside t hd f l j x w),funext fun z => hr _ _ ?_⟩
  let j : Selection P E k R := (z.1.1.1,z.1.2)
  let s := (z.2,z.1.1.2.1.1,fun i : ↥(outsiders hd f l j) => z.1.1.2.1.2 i.val)
  let y := fromOutside t hd f l j s z.1.1.2.2
  change F j s z.1.1.2.2 = F j (z.2,z.1.1.2.1.1,
    fun i : ↥(outsiders hd f l j) => y.1.1.2.1.2 i.val) z.1.1.2.2
  have he (i : ↥(outsiders hd f l j)) : y.1.1.2.1.2 i.val = z.1.1.2.1.2 i.val := by
    simp only [y,fromOutside,label,dite_eq_left i.property,s]
  simp only [he]
  rfl

/-- A single finite setup together with its sampling and probe resources. -/
structure Reservoir where
  k : ℕ
  R : ℕ
  t : ℕ
  X : Type
  P : Type
  E : Type
  [finX : Fintype X]
  [finP : Fintype P]
  [finE : Fintype E]
  v : FiniteSetup k X
  p : X → Fin k → X → ℝ
  hp : v.Marginals p
  hP : 2 * (R+1) ≤ Fintype.card P
  hk : Fintype.card P + Fintype.card E ≤ k

attribute [instance] Reservoir.finX Reservoir.finP Reservoir.finE

abbrev Reservoir.Draw (r : Reservoir) := Experiment r.k r.t r.R r.X r.P r.E × r.X

/-- Only the native public observation is chosen here. The list of
decoder probes will be held fixed during the public prediction search. -/
structure Disclosure (r : Reservoir) (m : ℕ) where
  d : ℕ
  D : ℕ
  hd : d ≤ r.R
  f : Slots m D ↪ Slots 1 r.R
  hf : Placed d f
  l : ℕ
  H : Type
  [finH : Fintype H]
  h : r.Draw → H
  visible : PublicOn hd f l h

attribute [instance] Disclosure.finH

namespace Disclosure

variable {r : Reservoir} {m b : ℕ} (a : Disclosure r m)

def law := (channel r.v r.p r.t r.hp r.hP r.hk a.hd a.f a.hf a.l).refLaw r.v

theorem nn (y) : 0 ≤ a.law y := by
  let c := channel r.v r.p r.t r.hp r.hP r.hk a.hd a.f a.hf a.l
  exact sum_nonneg fun j _ => mul_nonneg (c.nn j)
    (push_nn (c.K j) _ (c.knn j) (split_nn _ (r.v.original_nn (c.T j) (c.B j))) y)

theorem norm : ∑ y, a.law y = 1 := by
  let c := channel r.v r.p r.t r.hp r.hP r.hk a.hd a.f a.hf a.l
  unfold law OutsideChannel.refLaw mix
  rw [sum_comm]
  refine Eq.trans ?_ c.norm
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,push_sum _ (r.v.comparison (c.T j) (c.B j)) (c.knorm j)
    (split_sum _ (r.v.original_nn (c.T j) (c.B j)) (r.v.original_sum _ _)),mul_one]

/-- At the new outside set we retain exactly the old public marginal,
jointly with the fixed decoder probes. -/
theorem probes_overlap (c : Disclosure r m)
    (hs : ∀ j : Selection r.P r.E r.k r.R, selected a.f j = selected c.f j)
    (hr : Reads c.h a.h) {D : ℕ} (f : Slots m D ↪ Slots 1 r.R)
    (g : DecoderFamily m r.k r.R r.P r.E r.X) (u : Fin b → Fin r.t) :
    marginal a.law (fun z => (publicBits f g u z,a.h z)) =
      marginal c.law (fun z => (publicBits f g u z,a.h z)) := by
  refine channel_public_overlap a.hd a.f a.l r.v r.p r.hp r.hP r.hk a.hf
    c.hd c.f c.hf c.l hs _ ?_ ?_
  · exact PublicOn.pair _ _ _ ⟨fun j x w => positivePair f g u j x.2.1 x.1 w,rfl⟩ a.visible
  · exact PublicOn.pair _ _ _ ⟨fun j x w => positivePair f g u j x.2.1 x.1 w,rfl⟩
      (c.visible.of_reads hr)

end Disclosure

set_option maxHeartbeats 600000 in
/-- The first public display is chosen before any upper size bound.
The conclusion compares posterior errors on the *later* split law
at any intermediate announcement. No compatibility of the full laws or the native outputs is assumed. -/
theorem public_prediction_limit {ι : Type*} (U : Ultrafilter ι) {m b : ℕ}
    (r : ι → Reservoir) {S : ι → Type*} (size : ∀ i, S i → ℕ)
    (d : ∀ i, S i → Disclosure (r i) m) (seed : ∀ i, S i)
    {N₀ : ℕ} (hs : ∀ i, size i (seed i) ≤ N₀)
    (g : ∀ i, DecoderFamily m (r i).k (r i).R (r i).P (r i).E (r i).X)
    (u : ∀ i, Fin b → Fin (r i).t) {ε : ℝ} (hε : 0 < ε) :
    let G := fun i => publicBits (d i (seed i)).f (g i) (u i)
    ∃ (N : ℕ) (a : ∀ i, S i), (∀ i, size i (a i) ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ s, size i s ≤ L →
        let A := d i (a i)
        let C := d i s
        (∀ j : Selection (r i).P (r i).E (r i).k (r i).R, selected A.f j = selected C.f j) →
        ∀ (K : Type) [Fintype K] (k : (r i).Draw → K), Reads k A.h → Reads C.h k →
        ∀ (Y : Type) [Fintype Y] (x : (r i).Draw → Y),
        posteriorGap C.law (G i) x k ≤ posteriorGap C.law (G i) x C.h + ε := by
  intro G
  let M := (Fintype.card (PublicBits m b) : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  let η := ε / (M+1)
  have hη : 0 < η := by unfold η; positivity
  let e := fun i s y => energy (d i s).law (atom (G i) y) (d i s).h
  obtain ⟨N,a,ha,h⟩ := prediction_limit U size seed hs e
    (fun i s y => atom_energy_bounds _ _ _ y (d i s).nn (d i s).norm) hη
  refine ⟨N,a,ha,fun L => ?_⟩
  filter_upwards [h L] with i hi
  intro s hL A C ht K _ k hl hu Y _ x
  have hr : Reads C.h A.h := fun z w h => hl z w (hu z w h)
  have he (y) : e i (a i) y = energy C.law (atom (G i) y) A.h :=
    posterior_energy_eq _ _ _ _ _ _ (A.probes_overlap C ht hr (d i (seed i)).f (g i) (u i)) y
  have hm (y) : e i (a i) y ≤ e i s y := by
    rw [he]
    change _ ≤ energy C.law (atom (G i) y) C.h
    rw [← sub_nonneg,← step _ _ _ _ C.nn hr]
    exact sum_nonneg fun z _ => mul_nonneg (C.nn z) (sq_nonneg _)
  have he' (y) : Real.sqrt (energy C.law (atom (G i) y) C.h -
      energy C.law (atom (G i) y) k) ≤ η := by
    have hk : e i (a i) y ≤ energy C.law (atom (G i) y) k := by
      rw [he,← sub_nonneg,← step _ _ _ _ C.nn hl]
      exact sum_nonneg fun z _ => mul_nonneg (C.nn z) (sq_nonneg _)
    exact (Real.sqrt_le_sqrt (sub_le_sub le_rfl hk)).trans (hi s hL hm y)
  refine (posterior_coarse C.law (G i) x k C.h _ η C.nn C.norm hu he' le_rfl).trans
    (add_le_add le_rfl ?_)
  have ht' : (M + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
  change M * η / 2 ≤ ε
  linarith only [ht',hη,hε]

end UniversalClique.Native
