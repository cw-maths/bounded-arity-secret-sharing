module

public import UniversalClique.TableLocal
public import UniversalClique.ActualRepair

/-!
# Recovering short local panels from a different fine layout

Complete missing zero copies arbitrarily to compare native marks.
The fine panel only has the target zero copies in S. Every prior
slot is therefore used with its flag disabled, even if that slot
represents a real outsider in the fine experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {n d N D m k u t R s l L j : ℕ} {P E B X Y Z W : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R)

theorem target_surjective :
    Function.Surjective (targetData (k := k) (t := t) (X := X) (P := P) (E := E) f) := by
  rintro ⟨q,w,x,y,p⟩
  let h := fun i => if a : i ∈ selected f q then w ⟨i,a⟩ else x
  refine ⟨label q (((y,h),p),x),?_⟩
  have he : (fun i : ↥(selected f q) => h i.val) = w := by
    funext i
    simp only [h,dite_eq_left i.property]
  simp only [targetData,label,he]

variable {d' : ℕ} [Fintype X] (σ : Fin d × Fin n ↪ B) (τ : B ↪ Fin d' × Fin N)
    (ι : B ↪ E) (hu : u ≤ t) (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (r : ℝ → Y) (π : Y → Z)
    (a : Fin m ↪ Role n d) (O : Finset (Role n d)) (U : Finset (Fin n))
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (a' : Fin m ↪ Role N d') (O' : Finset (Role N d')) (U' : Finset (Fin N))
    (e' : Layout N d' R P E) (b' : FiniteScore.Sample N d' k)
    (mark : FiniteScore.Sample N d' k × X × X → (Fin k → Option X) → W)
    (hU : 2 ≤ U.card) (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (hz : ∀ (q : Selection P E k R) z, restrictSample e q (.inr z) = q.1 (.inr (ι (σ z))))
    (h : ∀ x ∈ U, ∃ i, At k e x i ∧ Available f s i (active O x))
    (pos : Positions k e' U' hs f l a' O')
    (hz' : ∀ (q : Selection P E k R) z, restrictSample e' q (.inr (τ z)) = q.1 (.inr (ι z)))
    (hm : ∀ w x w' x', mark w x = mark w' x' →
      v.mixMark p b' U' r w x = v.mixMark p b' U' r w' x')
    (hL : L ≤ u) (hj : u < j)

include hu hz hU hfull ha h pos hz' hm hL hj

theorem native_refinement (S : Finset (Fin m)) :
    Reads (panel (t := t) e' b' mark (S.map a') j)
      (panel e b (v.mixMark p b U (π ∘ r)) (S.map a) L) := by
  intro w w' he
  have locate (x : Fin n) (hx : x ∈ U) :
      ∃ i, At k e x i ∧ SlotAt k e' U' (S.map a') i (active (S.map a) x) := by
    by_cases h₀ : active (S.map a) x = true
    · obtain ⟨i,hi,hi'⟩ := mem_map.mp (of_decide_eq_true h₀ : Sum.inl x ∈ S.map a)
      refine ⟨target f i,?_,pos.live _ _ _ (fun _ => mem_map.mpr ⟨i,hi,rfl⟩)⟩
      intro q
      rw [← hi']
      exact congrArg (fun j : Fin m ↪ Fin k => j i) (ha q)
    obtain ⟨i,hi,hi'⟩ := h x hx
    refine ⟨i,hi,?_⟩
    rcases hi' with hp|⟨_,z,rfl⟩
    · obtain ⟨j,rfl⟩ := (mem_range_base hs i).mpr hp
      obtain ⟨y,hy,_,hy'⟩ := pos.prior O' (Subset.refl _) j
      exact ⟨y,hy,fun ht => (h₀ ht).elim,hy'⟩
    exact pos.live _ _ _ (fun ht => (h₀ ht).elim)
  have hT : S.map a ⊆ FiniteScore.native d U := by
    rw [← hfull]
    exact (map_subset_map.mpr (subset_univ _)).trans subset_union_left
  apply recover σ ι hu v p r π e b U (S.map a) hU hL hT hz
  intro x hx y hy _
  obtain ⟨i,hi,hi'⟩ := locate x hx
  obtain ⟨q,hq,hq'⟩ := locate y hy
  exact ⟨i,q,hi,hq,mark_eq τ ι hu e' b' U' v p r mark hm hz' hj he hi' hq'⟩


variable (ha' : ∀ q : Selection P E k R, a'.trans (restrictSample e' q) = keyTargets q.1 f q.2)
    (test : PhysicalTests k X) (ht : SymmetricTests test) (hjt : j ≤ t)

include ha' ht hjt

set_option maxHeartbeats 500000 in
/-- Refine the short panel on all target data. The lengths and the
numbers of roles in the two experiments can differ. -/
theorem local_refinement (S : Finset (Fin m)) (hS : S.Nonempty) (hcard : S.card ≤ 2) :
    Reads (localPanel (t := t) f a' e' b' test mark S j)
      (localPanel f a e b test (v.mixMark p b U (π ∘ r)) S L) := by
  intro z z'
  obtain ⟨w,rfl⟩ := target_surjective f z
  obtain ⟨w',rfl⟩ := target_surjective f z'
  intro he
  let A := a'.trans b'
  let dec := assignedTest test a'
  let emb := embedTarget (X := X) f e' b' (nativeRows t)
  have align := aligned f a' e' ha'
  have hh := small_observations A dec mark (S.map A) hS.map j
    (emb (targetData f w)) (emb (targetData f w')) he
  obtain ⟨hpub,hmark⟩ := Prod.mk.inj hh
  have hLj := hL.trans hj.le
  refine local_eq f a e b test _ ha ht S hcard (le_refl L) (hLj.trans hjt) ?_ ?_ ?_
  · apply native_refinement hs f σ τ ι hu v p r π a O U e b a' O' U' e' b' mark
      hU hfull ha hz h pos hz' hm hL hj S w w'
    have hsub : (S.map a').map b' ⊆ (univ.map a').map b' :=
      map_subset_map.mpr (map_subset_map.mpr (subset_univ S))
    have H := channel_target_agrees (t := t) f a' e' b' align _
      (see_block (fun _ => mark) hsub (le_refl j))
    unfold panel
    refine (H w).trans (Eq.trans ?_ (H w').symm)
    rw [map_map]
    exact hmark
  · have H := embed_public f a' e' b' test align hLj hjt
    refine (H w).symm.trans (Eq.trans ?_ (H w'))
    exact congrArg (fun x => fun i k r s => readPublic x i k (Fin.castLE hLj r)
      (Fin.castLE hLj s)) hpub
  intro htwo i hi
  have H := small_endpoint A dec mark S htwo i hi j
    (emb (targetData f w)) (emb (targetData f w')) he
  have hr (y : Experiment k t R X P E × X) :=
    (embed_site f a' e' b' test align hLj hjt i (targetData f y)).trans
      (targetSiteBits_eq f test (hLj.trans hjt) i y)
  exact (hr w).symm.trans ((congrArg (prefixSite hLj i) H).trans (hr w'))

omit hjt in
/-- These are the fine-to-coarse readouts on the actual repair input.
Apply separately to the candidates chosen by the two searches. -/
theorem repair_reads {g H : ℕ} (hjg : j ≤ g) (hg : g ≤ H) (hH : H ≤ t) :
    let obs := localPanel (t := t) f a e b test (v.mixMark p b U (π ∘ r))
    (∀ i, Reads (siteView f a' e' b' test mark g H i) (obs {i} L)) ∧
    ∀ i : Pairs m, Reads (pairView f a' e' b' test mark j g H i)
      (obs (endpoints i) L) := by
  intro obs
  constructor
  · intro i z z' he
    have hr := local_refinement hs f σ τ ι hu v p r π a O U e b a' O' U' e' b' mark
      hU hfull ha hz h pos hz' hm hL (hj.trans_le hjg) ha' test ht (hg.trans hH)
      {i} (singleton_nonempty i) (by simp)
    exact hr z z' ((site_eq_iff f a' e' b' test mark hg (hH.trans t.le_succ) i z z').mpr he)
  intro i z z' he
  have hr := local_refinement hs f σ τ ι hu v p r π a O U e b a' O' U' e' b' mark
    hU hfull ha hz h pos hz' hm hL hj ha' test ht (hjg.trans (hg.trans hH))
    (endpoints i) (by simp [endpoints]) (endpoints_card i).le
  exact hr z z' ((pair_eq_iff f a' e' b' test mark hjg hg (hH.trans t.le_succ) i z z').mpr he)

end UniversalClique.Native.Table
