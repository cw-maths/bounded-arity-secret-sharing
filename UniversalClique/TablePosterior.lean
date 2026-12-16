module

public import UniversalClique.TableRecords
public import UniversalClique.OutsideDecoder
public import UniversalClique.PosteriorCoarseArray

/-!
# Public decoder comparison for native array records

Transfer the first part of (7) to the physical split channel. Only the
retained panel can be transported. First discard the other zero keys
on the replica side, then project to the actual native records and
any shorter public decoder list on the channel side.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica RelativeEntropy
open scoped Classical

private theorem gap_tests {Ω Ω' G X H : Type} [Fintype Ω] [Fintype Ω']
    [Fintype G] [Fintype X] [Fintype H]
    (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H)
    (q : Ω' → ℝ) (g' : Ω' → G) (x' : Ω' → X) (h' : Ω' → H)
    (ht : ∀ F : G × X × H → ℝ,
      (∑ z, p z * F (g z,x z,h z)) = ∑ z, q z * F (g' z,x' z,h' z)) :
    posteriorGap p g x h = posteriorGap q g' x' h' := by
  have hm : marginal p (fun z => (g z,x z,h z)) =
      marginal q (fun z => (g' z,x' z,h' z)) := marginal_eq_of_tests ht
  simp only [posteriorGap_split,hm]

private theorem gap_project {Ω G X H G' X' : Type} [Fintype Ω] [Fintype G]
    [Fintype X] [Fintype H] [Fintype G'] [Fintype X']
    (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H)
    (g' : Ω → G') (x' : Ω → X') (hg : Reads g g') (hx : Reads x x') :
    posteriorGap p g' x' h ≤ posteriorGap p g x h := by
  refine le_trans (posterior_forget p g' x h x' fun _ _ e => hx _ _ (Prod.mk.inj e).1) ?_
  rw [posteriorGap_comm,posteriorGap_comm p g]
  exact posterior_forget p x g h g' fun _ _ e => hg _ _ (Prod.mk.inj e).1

/-- The abstract joint estimate uses classical equality at an arbitrary
index type. Transport across the resulting finite enumerations before
specializing to physical keys and target indices. -/
private theorem gap_instances {Ω G X H : Type}
    {o : Fintype Ω} {a : Fintype G} {b : Fintype X} {c : Fintype H}
    [o' : Fintype Ω] [a' : Fintype G] [b' : Fintype X] [c' : Fintype H]
    {p : Ω → ℝ} {g : Ω → G} {x : Ω → X} {h : Ω → H} {ε : ℝ}
    (he : @posteriorGap Ω G X H o a b c p g x h ≤ ε) :
    posteriorGap p g x h ≤ ε := by
  rw [Subsingleton.elim o o',Subsingleton.elim a a',Subsingleton.elim b b',
    Subsingleton.elim c c'] at he
  exact he

variable {n d k m D R s l t u L c g j : ℕ} {P E B X Z Y : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (e : Layout n d R P E)
    (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (he : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (univ.map a).map (restrictSample e q) = selected f q)
    (ho : ∀ q : Selection P E k R, O.map (restrictSample e q) = outsiders hs f l q)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "ch" => embedChannel e b (ordinaryOrder t)
local notation "pub" => TargetBits.publicBits (D := t+1) A dec
local notation "T" => univ.map a
local notation "nativePanel" => Replica.block (Replica.read (D := t+1) (fun _ => mark))

include he in
theorem probe_reads (hc : c ≤ g) (hg : g ≤ t) :
    Reads (fun y => pub g (ch y))
      (Native.publicBits f (selectDecoder f test) (Fin.castLE (hc.trans hg))) := by
  intro y y' h
  dsimp only at h
  have hh (w : Experiment k t R X P E × X) :=
    channel_target_agrees f a e b he (pub g) (TargetBits.public_visible A dec _ _) w
  rw [← embed_public f a e b test he hc hg y,← embed_public f a e b test he hc hg y',
    ← hh y,← hh y',h]

variable [Fintype P] [Fintype E] [Fintype X] [Fintype Y]
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
    (hf : Placed s f)

local notation "qref" => v.mixSplit p b T O (t+1)
local notation "law" => OutsideChannel.refLaw (channel v p t hp hP hk hs f hf l) v
local notation "ctx" => Table.panel (t := t) e b mark O L

include he ho

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 700000 in
theorem panel_gap (hg : g ≤ L) :
    posteriorGap law (fun y => pub g (ch y)) (Table.panel (t := t) e b mark (T ∪ O) L) ctx ≤
      posteriorGap qref (pub g) (nativePanel univ L) (nativePanel (O.map b) L) := by
  let S := (T ∪ O).map b
  have hsub : O.map b ⊆ S := map_subset_map.mpr subset_union_right
  let F := fun z => (pub g z,nativePanel S L z,nativePanel (O.map b) L z)
  have hv : VisibleInput S L F := by
    intro x y h
    exact Prod.ext (TargetBits.public_visible A dec S g x y
      (block_refines _ _ hg x y h)) (Prod.ext
        (see_block _ (Subset.refl _) le_rfl x y h) (see_block _ hsub le_rfl x y h))
  refine le_trans (b := posteriorGap qref (pub g) (nativePanel S L) (nativePanel (O.map b) L))
    (le_of_eq ?_) (posterior_forget qref (pub g) (nativePanel univ L) (nativePanel (O.map b) L)
      (nativePanel S L) ?_)
  · apply gap_tests
    intro φ
    exact channel_ref_mixed hs f l e b (ordinaryOrder t) T O (fun q => (he q).2)
      ho v p hp hP hk hf (r := L) (fun z => φ (F z))
      (fun x y h => congrArg φ (hv x y h))
  intro x y h
  exact (display_eq _).mpr fun flag ad ha =>
    (display_eq _).mp (Prod.mk.inj h).1 flag ad ⟨ha.1,subset_univ _⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
/-- The array output may use all its native vertices and edges. The
conditioning display contains only outside zero copies. -/
theorem records_gap [Fintype B] [Fintype Z] [Inhabited Z]
    (σ : B ↪ Fin d × Fin n) (ι : B ↪ E) (hu : u ≤ t) (U : Finset (Fin n)) (r : ℝ → Z)
    (hm : ∀ w x w' x', mark w x = mark w' x' →
      v.mixMark p b U r w x = v.mixMark p b U r w' x')
    (hz : ∀ (q : Selection P E k R) h, restrictSample e q (.inr (σ h)) = q.1 (.inr (ι h)))
    (pos : Positions k e U hs f l a O) (hl : u < L)
    (hc : c ≤ g) (hg : g ≤ L) (ht : g ≤ t) {ε : ℝ}
    (hj : TargetBits.JointVersions (v.mixProduct p b T (t+1)) qref A dec mark
      (O.map b) j g L ε) :
    let M := multiMarks ι hu v p r P
    posteriorGap law (Native.publicBits f (selectDecoder f test) (Fin.castLE (hc.trans ht)))
      (fun y => (vertices M hs f y.1,edges M f y.1)) ctx ≤ ε := by
  intro M
  have hbound := gap_instances hj.1
  have h₁ := (panel_gap hs f l a O e b test mark he ho v p hp hP hk hf hg (t := t)).trans hbound
  refine (gap_project law (fun y => pub g (ch y)) (Table.panel (t := t) e b mark (T ∪ O) L) ctx
    (Native.publicBits f (selectDecoder f test) (Fin.castLE (hc.trans ht)))
    (fun y => (vertices M hs f y.1,edges M f y.1)) (probe_reads f a e b test he hc ht)
    ?_).trans h₁
  intro y y' h
  exact (Prod.mk.inj (records_reads σ ι hu e b U v p r mark hm hz hl hs f l a O pos
    y y' h)).2

end UniversalClique.Native.Table
