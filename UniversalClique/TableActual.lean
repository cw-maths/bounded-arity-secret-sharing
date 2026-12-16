module

public import UniversalClique.TableThreshold
public import UniversalClique.TableImplement

/-!
# Error for the chosen local functions

The site and pair versions are fixed before the fine versions. This
allows the reference comparison to choose the latter. The repair on
the actual channel uses the same total extension on every redraw.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup Selective
open scoped Classical

variable {m n h s D c j g L u : ℕ} {r : Reservoir} {Y Z I : Type}
    (test : PhysicalTests r.k r.X) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (l : ℕ) (a : Fin m ↪ Role n h) (O : Finset (Role n h)) (U : Finset (Fin n))
    (e : Layout n h r.R r.P r.E) (b : FiniteScore.Sample n h r.k)
    (mark : FiniteScore.Sample n h r.k × r.X × r.X → (Fin r.k → Option r.X) → Y)
    (ι : I ↪ r.E) (hu : u ≤ r.t) (ρ : ℝ → Z) (σ : I ↪ Fin h × Fin n)
    (ha : ∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (pos : Positions r.k e U hs f l a O)
    (hz : ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample e q (.inr (σ i)) = q.1 (.inr (ι i)))
    (hm : ∀ w x w' x', mark w x = mark w' x' →
      r.v.mixMark r.p b U ρ w x = r.v.mixMark r.p b U ρ w' x')
    (ht : SymmetricTests test) (hj : u < j) (hjg : j ≤ g) (hg : g ≤ L) (hL : L ≤ r.t)

local notation "siteFine" => siteView (t := r.t) f a e b test mark g L
local notation "pairFine" => pairView (t := r.t) f a e b test mark j g L
local notation "A'" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget (X := r.X) f e b (nativeRows r.t)
local notation "obs" => fineBase (D := r.t+1) A' dec mark g L
local notation "mix" => r.v.mixProduct r.p b (univ.map a) (r.t+1)

include hu ha pos hz hm ht hj hjg hg hL

private theorem coarse_reads (T : Candidate r m) (eT : Layout T.n T.d r.R r.P r.E)
    (τ : Fin T.d × Fin T.n ↪ I) (π : Z → T.Y) (hπ : π ∘ ρ = T.r₁)
    (hT : T.Fits f eT) (hTu : T.L ≤ u)
    (hτ : ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample eT q (.inr i) = q.1 (.inr (ι (τ i))))
    (hloc : ∀ x ∈ T.U, ∃ i, At r.k eT x i ∧ Available f s i (active T.O x)) :
    (∀ i, Reads (siteFine i) (T.observe test f eT {i})) ∧
    ∀ i : Pairs m, Reads (pairFine i) (T.observe test f eT (endpoints i)) := by
  unfold Candidate.observe
  rw [← hπ]
  exact repair_reads hs f τ σ ι hu r.v r.p ρ π T.a T.O T.U eT T.b a O U e b mark
    T.hu T.full hT hτ hloc pos hz hm hTu hj ha test ht hjg hg hL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem actual_error {τ ε δ : ℝ} (hf : Placed s f) (herr : AccurateTests r test m δ)
    (A B : Candidate r m) (eA : Layout A.n A.d r.R r.P r.E) (eB : Layout B.n B.d r.R r.P r.E)
    (σA : Fin A.d × Fin A.n ↪ I) (σB : Fin B.d × Fin B.n ↪ I)
    (π : Z → A.Y) (ψ : Z → B.Y) (hπ : π ∘ ρ = A.r₁) (hψ : ψ ∘ ρ = B.r₁)
    (hA : A.Fits f eA) (hB : B.Fits f eB) (hc : A.L ≤ c) (hcu : c ≤ u) (hBu : B.L ≤ u)
    (hzA : ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample eA q (.inr i) = q.1 (.inr (ι (σA i))))
    (hzB : ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample eB q (.inr i) = q.1 (.inr (ι (σB i))))
    (hlA : ∀ x ∈ A.U, ∃ i, At r.k eA x i ∧ Available f s i (active A.O x))
    (hlB : ∀ x ∈ B.U, ∃ i, At r.k eB x i ∧ Available f s i (active B.O x))
    (hp : DriftBound f r.v r.p r.hp r.hP r.hk (fun i : Pairs m => targetPairBit f test i.val)
        (fun i => A.observe test f eA (endpoints i)) pairFine τ ε)
    (hv : DriftBound f r.v r.p r.hp r.hP r.hk (twoWay f a e b test c)
        (fun i => B.observe test f eB {i}) siteFine τ ε) :
    ∃ (W : Fin m → B.Panel → Site (Fin m) c → ℝ) (Q : Pairs m → A.Panel → Bool → ℝ),
      (∀ i w, Law (W i w)) ∧ (∀ i w, Law (Q i w)) ∧
      ∀ (F : Fin m → SiteArg m r.k r.t g Y → Site (Fin m) j → ℝ)
        (G : Pairs m → PairArg m r.k r.t j Y → Bool → ℝ),
      (∀ i, Version mix (TargetBits.site A' dec j i)
        (fun z => localSite A' g i (obs z)) (F i)) →
      (∀ i, Version mix (pair A' dec i.val.1 i.val.2)
        (fun z => localPair A' j g (endpoints i)
          ((fun k => TargetBits.site A' dec j k z),obs z)) (G i)) →
      ∀ bit, (∑ y, (channel r.v r.p r.t r.hp r.hP r.hk hs f hf l).law r.v bit y *
        (let z := targetData f y
         ∑ out, repair (fun i => F i (siteFine i z))
           (fun i => W i (B.observe test f eB {i} z))
           (fun _ => prefixBoth (V := Fin m) (hcu.trans hj.le))
           (fun x i => G i (localPair A' j g (endpoints i) (x,obs (emb z))))
           (fun x i => Q i (A.replace test f eA hc x i z)) τ (fun _ _ _ => False)
           ((fun i => targetPairBit f test i.val z),(fun i => twoWay f a e b test j i z)) out *
             (if out.1 = fun _ => bit then 0 else 1))) ≤ 2 * δ + 2 * ε := by
  have hr := coarse_reads test hs f l a O U e b mark ι hu ρ σ ha pos hz hm ht hj hjg hg hL
  have hs' := (hr B eB σB ψ hψ hB hBu hzB hlB).1
  have hp' := (hr A eA σA π hπ hA (hc.trans hcu) hzA hlA).2
  have he : (fun i z => A.replace test f eA hc (fun k => twoWay f a e b test c k z) i z) =
      (fun i => A.observe test f eA (endpoints i)) := by
    funext i z
    have hct := hcu.trans hu
    rw [funext (twoWay_eq f a e b test ha ht hct),← funext (twoWay_eq f A.a eA A.b test hA ht hct)]
    exact replacement_actual f A.a eA A.b test _ hc hct i z
  have nn := targetProduct_nn (P := r.P) (E := r.E) f r.v r.p r.t r.hp
  choose W hW using fun i => version_exists _ nn (twoWay f a e b test c i)
    (B.observe test f eB {i})
  choose Q hQ using fun i : Pairs m => version_exists _ nn (targetPairBit f test i.val)
    (A.observe test f eA (endpoints i))
  refine ⟨W,Q,fun i w => ⟨(hW i).nn w,(hW i).norm w⟩,
    fun i w => ⟨(hQ i).nn w,(hQ i).norm w⟩,?_⟩
  intro F G hF hG bit
  refine actual_repair_views f a e b test mark r.v r.p r.hp r.hP r.hk
    (aligned f a e ha) (hcu.trans hj.le) hjg hg (hL.trans r.t.le_succ)
    (fun i => B.observe test f eB {i}) (A.replace test f eA hc) hs' ?_ hv ?_
    F G W Q hF hG hW ?_ hs hf l bit (herr hs f hf l bit)
  · intro i
    rw [congrFun he i]
    exact hp' i
  · rw [he]
    exact hp
  intro i
  rw [congrFun he i]
  exact hQ i

end UniversalClique.Native.Table
