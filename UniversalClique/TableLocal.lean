module

public import UniversalClique.TableOrient
public import UniversalClique.TablePrivate

/-!
# Short site and pair predictors on one array layout

The site predictor sees the public observation and one site record.
The pair predictor also sees the other endpoint, their label and the
two short mixed histories. In particular neither reads an outside key.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {n m d k R D t c L u s : ℕ} {P E X Y Z B : Type}
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Z)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a

theorem local_eq
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (ht : SymmetricTests test) (S : Finset (Fin m)) (hS : S.card ≤ 2)
    (hL : L ≤ c) (hc : c ≤ t) {w w' : Experiment k t R X P E × X}
    (hn : panel e b mark (S.map a) L w = panel e b mark (S.map a) L w')
    (hp : Native.publicBits f (selectDecoder f test) (Fin.castLE hc) w =
      Native.publicBits f (selectDecoder f test) (Fin.castLE hc) w')
    (hm : S.card = 2 → ∀ i ∈ S, Native.siteBits f (selectDecoder f test)
      (Fin.castLE (hL.trans hc)) i w = Native.siteBits f (selectDecoder f test)
        (Fin.castLE (hL.trans hc)) i w') :
    localPanel f a e b test mark S L (targetData f w) =
      localPanel f a e b test mark S L (targetData f w') := by
  unfold panel at hn
  have hsub : (S.map a).map b ⊆ (univ.map a).map b :=
    map_subset_map.mpr (map_subset_map.mpr (subset_univ S))
  have h := channel_target_agrees (t := t) f a e b (aligned f a e ha) _
    (see_block (fun _ => mark) hsub (le_refl L))
  have hbase := (h w).symm.trans (hn.trans (h w'))
  rw [map_map] at hbase
  refine (display_eq _).mpr fun g r hr => ?_
  cases g
  · exact Prod.ext (congrArg some ((display_eq _).mp hbase false r ⟨hr.1.1,hr.2⟩)) rfl
  have hz := card_lt_card (show zeros r ⊂ S.map A from ⟨hr.2,hr.1.2 rfl⟩)
  rw [card_map] at hz
  refine mark_recovers A dec mark L ((hL.trans hc).trans t.le_succ) r hr.1.1
    (by omega) _ _ (ordered_public f a e b test ha ht hL hc w w' hp) ?_
  intro i hi
  have hpos := card_pos.mpr (show (zeros r).Nonempty from ⟨_,hi⟩)
  exact ordered_site f a e b test ha ht (hL.trans hc) i w w'
    (hm (by omega) i ((mem_map' A).mp (hr.2 hi)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
/-- The same placement works for all tests, roundings, kernels and
depths within the public budget. In the pair observation only the
endpoint histories use mixed decoder bits. -/
theorem short_private [Fintype P] [Fintype E] (hs : s ≤ R) (hf : Placed s f)
    (O : Finset (Role n d)) (U : Finset (Fin n))
    (hdj : Disjoint (univ.map a) O) (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (hO : O.card ≤ 2*s) (hP : n ≤ Fintype.card P) (hU : 2 ≤ U.card)
    (σ : Fin d × Fin n ↪ B) (ι : B ↪ E) :
    ∃ e : Layout n d R P E,
      (∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2) ∧
      (∀ q : Selection P E k R, ∀ z, restrictSample e q (.inr z) = q.1 (.inr (ι (σ z)))) ∧
      (∀ q : Selection P E k R, ∀ l, O.map (restrictSample e q) ⊆ outsiders hs f l q) ∧
      (∀ x ∈ U, ∃ i, At k e x i ∧ Available f s i (active O x)) ∧
      ∀ {u t c L : ℕ} {X Y Z : Type} [Fintype X] [Fintype B] [Fintype Y] [Inhabited Y]
        (l : ℕ) (hu : u ≤ t) (hc : c ≤ t) (hL : L ≤ c), L ≤ u →
        ∀ (b : FiniteScore.Sample n d k) (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
          (r : ℝ → Y) (π : Y → Z) (test : PhysicalTests k X), SymmetricTests test →
        ∀ (model : Announcement m D s (MultiMark B u Y) →
            ArrayModel.Kernels m (Vertex s (MultiMark B u Y))
              (Arm (MultiMark B u Y)) (Cell (MultiMark B u Y))),
        let M := multiMarks ι hu v p r P
        let ann := multiAnnouncement (P := P) ι hu v p r hs f l
        let pub := fun w => (ann w,Native.publicBits f (selectDecoder f test) (Fin.castLE hc) w)
        let out := fun w => (model (ann w)).draw (vertices M hs f w.1) (edges M f w.1)
        let mix := Native.siteBits f (selectDecoder f test) (Fin.castLE (hL.trans hc))
        let obs := fun S w => localPanel (t := t) f a e b test (v.mixMark p b U (π ∘ r)) S L
          (targetData f w)
        (∀ i, Reads (fun w => (pub w,(out w).1 i)) (obs {i})) ∧
        ∀ j : Pairs m, Reads (fun w =>
          (pub w,(out w).1 j.val.1,(out w).1 j.val.2,(out w).2 j.val,
            mix j.val.1 w,mix j.val.2 w)) (obs (endpoints j)) := by
  obtain ⟨e,ha,hz,ho,h⟩ := short_layout (k := k) hs f hf a O U hdj hfull hO hP (σ.trans ι)
  refine ⟨e,ha,hz,ho,h,?_⟩
  intro u t c L X Y Z _ _ _ _ l hu hc hL hLu b v p r π test ht model M ann pub out mix obs
  have native_eq (S) {w w' : Experiment k t R X P E × X} :=
    private_panel (w := w) (w' := w') hs f S l σ ι hu v p r π e b U a O hU hLu hfull ha hz h model
  constructor
  · intro i w w' he
    obtain ⟨hp,hi⟩ := Prod.mk.inj he
    obtain ⟨hann,hpub⟩ := Prod.mk.inj hp
    apply local_eq f a e b test _ ha ht {i} (by simp) hL hc _ hpub (by simp)
    exact native_eq {i} hann (by simpa using hi) (by simp)
  intro j w w' he
  obtain ⟨hp,he⟩ := Prod.mk.inj he
  obtain ⟨hann,hpub⟩ := Prod.mk.inj hp
  obtain ⟨hi,he⟩ := Prod.mk.inj he
  obtain ⟨hj,he⟩ := Prod.mk.inj he
  obtain ⟨hij,he⟩ := Prod.mk.inj he
  obtain ⟨hmi,hmj⟩ := Prod.mk.inj he
  refine local_eq f a e b test _ ha ht (endpoints j) (endpoints_card j).le hL hc
    (native_eq _ hann ?_ ?_) hpub ?_
  · intro i hmem
    rcases mem_insert.mp hmem with rfl|h'
    · exact hi
    rw [mem_singleton.mp h']
    exact hj
  · intro x hx y hy hxy
    simp only [endpoints,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (lt_irrefl _ hxy).elim
    · exact hij
    · exact (j.property.not_gt hxy).elim
    exact (lt_irrefl _ hxy).elim
  intro _ i hmem
  rcases mem_insert.mp hmem with rfl|h'
  · exact hmi
  rw [mem_singleton.mp h']
  exact hmj

end UniversalClique.Native.Table
