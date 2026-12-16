module

public import UniversalClique.TableLayout
public import UniversalClique.MultiPrivacy

/-!
# Array records determined by the split panels

All readouts are uniform in the hidden assignment. The public readout
uses no target zero keys. A single-site readout adds just that target,
including for arms pointing at other targets.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore ArrayModel
open scoped Classical

variable {n d k m D R s l t u L : ℕ} {P E B X Z Y : Type} [Fintype X]
    (σ : B ↪ Fin d × Fin n) (ι : B ↪ E) (hu : u ≤ t)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (hm : ∀ w x w' x', mark w x = mark w' x' →
      v.mixMark p b U r w x = v.mixMark p b U r w' x')
    (hz : ∀ (q : Selection P E k R) c,
      restrictSample e q (.inr (σ c)) = q.1 (.inr (ι c)))
    (hl : u < L) (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d))
    (pos : Positions k e U hs f l a O)

local notation "M" => multiMarks ι hu v p r P
local notation "short" => Table.panel (t := t) e b mark
local notation "blocks" => agree σ ι hu e b U v p r mark hm hz hl

include hm hz hl pos

private theorem feature_eq {T : Finset (Role n d)} (hT : O ⊆ T)
    {w w' : Experiment k t R X P E × X} (he : short T L w = short T L w')
    {i : Slots 1 R} {g : Bool} (hi : SlotAt k e U T i g) :
    atSlot M hs w.1 i g = atSlot M hs w'.1 i g :=
  Prod.ext (blocks he hi hi) (funext fun j => blocks he hi (pos.prior T hT j))

variable [Inhabited Z]

local notation "feat" => feature_eq σ ι hu e b U v p r mark hm hz hl hs f l a O pos
local notation "ann" => multiAnnouncement (P := P) ι hu v p r hs f l

theorem announcement_reads {T : Finset (Role n d)} (hT : O ⊆ T) :
    Reads (short T L) ann := by
  intro w w' he
  have live (i) := pos.live T i false (by simp)
  refine Prod.ext (history_eq M hs f l w.1 w'.1 ?_ ?_) (Prod.ext
    (funext fun i => feat hT he (live i)) ?_)
  · exact funext fun i => funext fun j => blocks he (pos.prior T hT i) (pos.prior T hT j)
  · exact fun x hx => funext fun g =>
      feat hT he ((pos.past T hT x hx).weaken g (fun _ => rfl))
  funext ij
  change (edges M f w.1 ij).1.1 = (edges M f w'.1 ij).1.1
  by_cases h : ij.1 < ij.2
  · simp only [edges,ite_eq_left h]
    exact congrFun (congrFun (blocks he (live ij.1) (live ij.2)) false) false
  simp only [edges,ite_eq_right h]

theorem records_reads :
    Reads (short (univ.map a ∪ O) L) (fun w =>
      (ann w, vertices M hs f w.1, edges M f w.1)) := by
  intro w w' he
  let T := univ.map a ∪ O
  have hT : O ⊆ T := subset_union_right
  have live (i) (g) := pos.live T i g (fun _ =>
    mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  refine Prod.ext (announcement_reads σ ι hu e b U v p r mark hm hz hl hs f l a O pos
    hT w w' he) (Prod.ext (funext fun i => funext fun g => feat hT he (live i g)) ?_)
  funext ij
  by_cases h : ij.1 < ij.2
  · simp only [edges,ite_eq_left h]
    exact congrArg tile (blocks he (live ij.1 true) (live ij.2 true))
  simp only [edges,ite_eq_right h]

set_option synthInstance.maxSize 4096 in
theorem site_reads [Fintype B] [Fintype Z] (i : Fin m)
    (model : Announcement m D s (MultiMark B u Z) →
      Kernels m (Vertex s (MultiMark B u Z)) (Arm (MultiMark B u Z)) (Cell (MultiMark B u Z))) :
    Reads (short (insert (a i) O) L) (fun w =>
      (ann w, ((model (ann w)).draw (vertices M hs f w.1) (edges M f w.1)).1 i)) := by
  intro w w' he
  let T := insert (a i) O
  have hT : O ⊆ T := subset_insert _ _
  have hc := announcement_reads σ ι hu e b U v p r mark hm hz hl hs f l a O pos hT w w' he
  dsimp only
  rw [hc]
  have own (g) := pos.live T i g (fun _ => mem_insert_self _ _)
  have other (j) := pos.live T j false (by simp)
  refine Prod.ext rfl (Prod.ext (funext fun g => feat hT he (own g)) ?_)
  funext j
  by_cases h : i < j
  · simp only [Kernels.draw,ite_eq_left h,edges]
    have ht := blocks he (own true) (other j)
    exact Prod.ext (congrFun (congrFun ht false) false) (congrFun (congrFun ht true) false)
  by_cases h' : j < i
  · simp only [Kernels.draw,ite_eq_right h,ite_eq_left h',edges]
    have ht := blocks he (other j) (own true)
    exact Prod.ext (congrFun (congrFun ht false) false) (congrFun (congrFun ht false) true)
  simp only [Kernels.draw,ite_eq_right h,ite_eq_right h']

end UniversalClique.Native.Table
