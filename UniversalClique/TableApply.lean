module

public import UniversalClique.TableEndgame

/-!
# The sampled witnesses supply the local kernels of the channel
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup Selective RelativeEntropy
open scoped Classical

private theorem swap_public {Ω U V Z : Type} [Fintype Ω] [Fintype U] [Fintype V] [Fintype Z]
    {p q : Ω → ℝ} {u : Ω → U} {v : Ω → V} {z : Ω → Z}
    (h : marginal p (fun y => ((u y,v y),z y)) = marginal q (fun y => ((u y,v y),z y))) :
    marginal p (fun y => ((v y,u y),z y)) = marginal q (fun y => ((v y,u y),z y)) := by
  funext w
  rcases w with ⟨⟨b,a⟩,c⟩
  simpa only [marginal,Prod.mk.injEq,and_comm] using congrFun h ((a,b),c)

variable {m n h s D c j g L d N : ℕ} {r : Reservoir} {Y Z I : Type}
    [Fintype I] [Fintype Y] [Fintype Z] [Inhabited Z]
    (test : PhysicalTests r.k r.X) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (hf : Placed s f) (l : ℕ) (a : Fin m ↪ Role n h) (O : Finset (Role n h)) (U : Finset (Fin n))
    (e : Layout n h r.R r.P r.E) (b : FiniteScore.Sample n h r.k)
    (mark : FiniteScore.Sample n h r.k × r.X × r.X → (Fin r.k → Option r.X) → Y)
    (ι : I ↪ r.E) (hu : N+1 ≤ r.t) (ρ : ℝ → Z) (σ : I ↪ Fin h × Fin n)
    (ha : ∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (pos : Positions r.k e U hs f l a O)
    (ho : ∀ q : Selection r.P r.E r.k r.R, O.map (restrictSample e q) = outsiders hs f l q)
    (hz : ∀ (q : Selection r.P r.E r.k r.R) i,
      restrictSample e q (.inr (σ i)) = q.1 (.inr (ι i)))
    (hmk : ∀ w x w' x', mark w x = mark w' x' →
      r.v.mixMark r.p b U ρ w x = r.v.mixMark r.p b U ρ w' x')
    (ht : SymmetricTests test) (hj : N+1 < j) (hjg : j ≤ g) (hg : g ≤ L) (hL : L ≤ r.t)
    (hd : d ≤ r.t)

local notation "V" => MultiMark I (N+1) Z
local notation "M" => multiMarks ι hu r.v r.p ρ r.P
local notation "ann" => multiAnnouncement (P := r.P) ι hu r.v r.p ρ hs f l
local notation "bits" => Native.publicBits f (selectDecoder f test) (Fin.castLE hd)
local notation "ch" => channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
local notation "A'" => a.trans b
local notation "dec" => assignedTest test a
local notation "mix" => r.v.mixProduct r.p b (univ.map a) (r.t+1)
local notation "splitM" => r.v.mixSplit r.p b (univ.map a) O (r.t+1)
local notation "obsv" => channelObservations (t := r.t) f a O e b test mark j g L

include ha pos ho hz hmk ht hj hjg hg hL
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1600000 in
theorem sampled {C δ τ ε η ξ : ℝ} (hm : 2 ≤ m) (hav : r.v.Accurate δ)
    (hw : r.v.setup.Within C) (hτ : 0 ≤ τ) (herr : AccurateTests r test m δ)
    (A B : Candidate r m) (π : Z → A.Y) (ψ : Z → B.Y)
    (hπ : π ∘ ρ = A.r₁) (hψ : ψ ∘ ρ = B.r₁)
    (hA : A.size ≤ c) (hcd : c ≤ d) (hB : B.size ≤ d) (hdN : d ≤ N)
    (hNs : N+1 ≤ s) (hI : N+1 ≤ Fintype.card I)
    (hjoint : JointVersions mix splitM A' dec mark (O.map b) j g L ε)
    (hmodel : ProbedModel ((ch).refLaw r.v) Prod.fst (history M hs f l) (vertices M hs f)
      (fun x => x false) (edges M f) Prod.fst default bits (3*ε))
    (hdrift : ∀ eA eB, A.Fits f eA → B.Fits f eB →
      DriftBound f r.v r.p r.hp r.hP r.hk (fun i : Pairs m => targetPairBit f test i.val)
        (fun i => A.observe test f eA (endpoints i))
        (pairView f a e b test mark j g L) τ ε ∧
      DriftBound f r.v r.p r.hp r.hP r.hk (twoWay f a e b test c)
        (fun i => B.observe test f eB {i}) (siteView f a e b test mark g L) τ ε)
    (hsmall : 2*δ + 2*ε ≤ ξ/8)
    (hclose : 2*(2*ε + (Fintype.card (Fin m) + Fintype.card (Pairs m) : ℝ)*τ) + 3*ε ≤ η/4) :
    r.v.Extracts m ξ η := by
  obtain ⟨model,_,hb⟩ := hmodel
  obtain ⟨eA,σA,hc,hfa,hza,hla,ha'⟩ :=
    A.implement test hs f l ι hu ρ hd ht hf hA hcd hdN hNs hI π hπ
  obtain ⟨eB,σB,hb',hfb,hzb,hlb,hb''⟩ :=
    B.implement test hs f l ι hu ρ hd ht hf hB le_rfl hdN hNs hI ψ hψ
  obtain ⟨hp,hv⟩ := hdrift eA eB hfa hfb
  obtain ⟨W,Q,hW,hQ,her⟩ := actual_error test hs f l a O U e b mark ι hu ρ σ ha pos hz hmk
    ht hj hjg hg hL hf herr A B eA eB σA σB π ψ hπ hψ hfa hfb hc
    (hcd.trans (hdN.trans (Nat.le_succ _))) (hb'.trans (hdN.trans (Nat.le_succ _)))
    hza hzb hla hlb hp hv
  choose readSite hrs using (hb'' model).1
  choose readPair hrp using (ha' model).2
  let pub := fun y : r.Draw => (bits y,ann y)
  let out := fun y : r.Draw => (model (ann y)).draw (vertices M hs f y.1) (edges M f y.1)
  let D' : PublicBits m d × Announcement m D s V →
      LocalDraw m (Vertex s V) (Arm V) (Cell V) B.Panel A.Panel (Site (Fin m) c) :=
    fun w => {
      site := fun i v => readSite i (w.swap,v)
      edge := fun i v t l x y => readPair i (w.swap,v,t,l,x,y)
      p := W
      q := Q
      hp := hW
      hq := hQ }
  have hbits : PublicOn hs f l pub :=
    PublicOn.pair _ _ _ ⟨fun q x w =>
      positivePair f (selectDecoder f test) (Fin.castLE hd) q x.2.1 x.1 w,rfl⟩
      (multi_public ι hu r.v r.p ρ hs f l)
  have hpub (bit) : marginal ((ch).law r.v bit) pub = marginal ((ch).refLaw r.v) pub := by
    obtain ⟨H,hH⟩ := hbits
    rw [hH]
    exact channel_public hs f l r.v r.p r.t r.hp r.hP r.hk hf hav hm bit H
  have hread : Reads (fun y : r.Draw => (obsv y).2) (fun y => (out y,pub y)) := by
    intro y y' hy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hy
    have hbit := probe_reads f a e b test (aligned f a e ha)
      (hdN.trans ((Nat.le_succ N).trans (hj.le.trans hjg))) (hg.trans hL) y y' h₁
    obtain ⟨hAnn,hVE⟩ := Prod.mk.inj (records_reads σ ι hu e b U r.v r.p ρ mark hmk hz
      (hj.trans_le (hjg.trans hg)) hs f l a O pos y y' h₂)
    obtain ⟨hV,hE⟩ := Prod.mk.inj hVE
    refine Prod.ext ?_ (Prod.ext hbit hAnn)
    change out y = out y'
    unfold out
    rw [hAnn,hV,hE]
  obtain ⟨read,hr⟩ := factor_readout hread
  refine endgame test hs f hf l a O e b mark ha ho
    (hcd.trans (hdN.trans ((Nat.le_succ _).trans hj.le))) hjg hg hL D'
    (fun w => model w.2) out pub hm hav hw hτ hjoint hb hpub read hr ?_ ?_ hsmall hclose
  · intro i
    exact swap_public (site_privacy f a e b test mark ha ι hu r.v r.p ρ hs l
      r.hp hav hm hf r.hP r.hk model hd j g L hg i)
  intro F G hF hG bit
  have hsite (y : r.Draw) (i : Fin m) :
      (D' (pub y)).p i ((D' (pub y)).addr (out y) i) =
      W i (B.observe test f eB {i} (targetData f y)) := congrArg (W i) (hrs i y)
  have hedge (y : r.Draw) (x : Fin m → Site (Fin m) c) (i : Pairs m) :
      (D' (pub y)).q i ((D' (pub y)).pairAddr (out y) x i) =
      Q i (A.replace test f eA hc x i (targetData f y)) := congrArg (Q i) (hrp i y x)
  simp only [hsite,hedge]
  exact her F G hF hG bit

end UniversalClique.Native.Table
