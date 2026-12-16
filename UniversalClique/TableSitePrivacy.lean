module

public import UniversalClique.TableImplement

/-!
# Single-site privacy of the inputs to selective repair

The decision whether to redraw a site can use its fine local predictor.
Even the joint observation of that predictor's input, the unprojected
mixed history and the site's native record has equal laws in both branches.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup RelativeEntropy
open scoped Classical

variable {k m s R D t u d n h : ℕ} {P E X Y Z B : Type}
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n h)
    (e : Layout n h R P E) (b : FiniteScore.Sample n h k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n h k × X × X → (Fin k → Option X) → Y)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget f e b (nativeRows t)

private def oneKey (i : Fin m) (y : Experiment k t R X P E × X) :=
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  (q,y.1.1.2.1.1,y.1.1.2.2,y.2,y.1.1.2.1.2 (keyTargets q.1 f q.2 i))

include ha in
private theorem on_one {G : Type} {j : ℕ} (i : Fin m)
    (F : MixSpace n h k (t+1) X → G) (hF : VisibleInput {A i} j F) :
    Reads (oneKey (X := X) (P := P) (E := E) f i) (fun y => F (emb (targetData f y))) := by
  intro y y' he
  obtain ⟨hq,he⟩ := Prod.mk.inj he
  obtain ⟨hx,he⟩ := Prod.mk.inj he
  obtain ⟨hp,he⟩ := Prod.mk.inj he
  obtain ⟨hm,hkey⟩ := Prod.mk.inj he
  have hz (w : Experiment k t R X P E × X) :
      (emb (targetData f w)).2 (A i) none =
        w.1.1.2.1.2 (keyTargets w.1.1.1 f w.1.2 i) := by
    let q : Selection P E k R := (w.1.1.1,w.1.2)
    have H : align b (restrictSample e q) (A i) = keyTargets q.1 f q.2 i := by
      rw [Function.Embedding.trans_apply,align_apply]
      exact congrArg (fun z : Fin m ↪ Fin k => z i) (ha q)
    have ht : align b (restrictSample e q) (A i) ∈ selected f q := H.symm ▸ (selectedKey f q i).property
    rw [embedTarget_zero f e b _ _ _ ht]
    exact congrArg w.1.1.2.1.2 H
  refine visible_of_agree hF (emb (targetData f y)) (emb (targetData f y')) ?_ ?_ ?_
  · exact Prod.ext (congrArg (restrictSample e) hq) (Prod.ext hx hm)
  · intro r hr
    rw [mem_singleton.mp hr,hz,hz]
    exact hkey
  intro r z
  simp only [embedTarget,targetData,hq,hp]

variable [Fintype X] [Fintype P] [Fintype E] [Fintype B] [Fintype Z] [Inhabited Z]
    (ι : B ↪ E) (hu : u ≤ t) (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (ρ : ℝ → Z) (hs : s ≤ R) (l : ℕ)

local notation "V" => MultiMark B u Z
local notation "M" => multiMarks ι hu v p ρ P
local notation "ann" => multiAnnouncement (P := P) ι hu v p ρ hs f l

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 500000 in
include ha in
theorem site_privacy {δ : ℝ} (hp : v.Marginals p) (hw : v.Accurate δ)
    (hm : 2 ≤ m) (hf : Placed s f) (hP : 2*(R+1) ≤ Fintype.card P)
    (hk : Fintype.card P + Fintype.card E ≤ k)
    (model : Announcement m D s V → ArrayModel.Kernels m (Vertex s V) (Arm V) (Cell V))
    (hd : d ≤ t) (j g L : ℕ) (hg : g ≤ L) (i : Fin m) :
    let ch := channel v p t hp hP hk hs f hf l
    let H := fun y : Experiment k t R X P E × X =>
      ((ann y,Native.publicBits f (selectDecoder f test) (Fin.castLE hd) y),
        ((model (ann y)).draw (vertices M hs f y.1) (edges M f y.1)).1 i,
        siteView f a e b test mark g L i (targetData f y),
        twoWay f a e b test j i (targetData f y))
    marginal (ch.law v false) H = marginal (ch.law v true) H := by
  intro ch H
  let priv := multiPrivate (P := P) ι hu v p ρ hs f l model i
  have hr : Reads priv H := by
    intro y y' he
    obtain ⟨hq,he⟩ := Prod.mk.inj he
    obtain ⟨hx,he⟩ := Prod.mk.inj he
    obtain ⟨hg',he⟩ := Prod.mk.inj he
    obtain ⟨hm',he⟩ := Prod.mk.inj he
    obtain ⟨hi,he⟩ := Prod.mk.inj he
    obtain ⟨hann,hrec⟩ := Prod.mk.inj he
    have hk' : oneKey f i y = oneKey f i y' :=
      Prod.ext hq (Prod.ext hx (Prod.ext hg' (Prod.ext hm' hi)))
    have heq : Native.publicBits f (selectDecoder f test) (Fin.castLE hd) y =
        Native.publicBits f (selectDecoder f test) (Fin.castLE hd) y' := by
      simp only [Native.publicBits,hq,hx,hg',hm']
    exact Prod.ext (Prod.ext hann heq)
      (Prod.ext hrec (Prod.ext
        (on_one f a e b ha i _ (localSite_visible A dec mark i hg) y y' hk')
        (on_one f a e b ha i _ (see_site A dec i (mem_singleton_self _) (le_refl j)) y y' hk')))
  obtain ⟨G,hG⟩ := factor_readout hr
  have H' (bit) : marginal (ch.law v bit) H = marginal (marginal (ch.law v bit) priv) G := by
    rw [show H = G ∘ priv from (funext hG).symm]
    exact (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) (ch.law v bit) priv G)).symm
  rw [H',H']
  exact congrArg (fun q => marginal q G) (multi_private ι hu v p ρ hs f l model i hp hw hm hf hP hk)

end UniversalClique.Native.Table
