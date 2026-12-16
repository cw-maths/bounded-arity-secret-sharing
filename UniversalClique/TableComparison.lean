module

public import UniversalClique.TablePosterior

/-!
# A fine public comparison from the setup cost bound

The observed synthetic keys can already be fixed in the array.
Extend their placement to all synthetic roles. Use a product rounding
so that the same panel works for truncation and the given array.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica
open scoped Classical

theorem panel_public {n d k R m s D t : ℕ} {P E X Y : Type}
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (O : Finset (Role n d)) (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y) (L : ℕ)
    (ho : ∀ q : Selection P E k R, O.map (restrictSample e q) = outsiders hs f l q) :
    PublicOn hs f l (panel (t := t) e b mark O L) := by
  refine ⟨fun j x w => panel e b mark O L (fromOutside t hs f l j x w),?_⟩
  funext y
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  let s' := (y.2,y.1.1.2.1.1,fun i : ↥(outsiders hs f l q) => y.1.1.2.1.2 i.val)
  let y' := fromOutside t hs f l q s' y.1.1.2.2
  let ch := embedChannel (X := X) e b (ordinaryOrder t)
  refine visible_of_agree (see_block (fun _ => mark) (Subset.refl (O.map b)) (le_refl L))
    (ch y) (ch y') rfl ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
  let j := align b (restrictSample e q) (b z)
  have hj : j ∈ outsiders hs f l q := by
    rw [← ho q]
    exact mem_map.mpr ⟨z,hz,(align_apply _ _ _).symm⟩
  change y.1.1.2.1.2 j = y'.1.1.2.1.2 j
  simp only [y',fromOutside,label,dite_eq_left hj,s']

private theorem extend_addresses {B E : Type} [Fintype B] [Fintype E] {n d : ℕ}
    (ι : B ↪ E) (hb : Fintype.card B ≤ d*n) (he : d*n ≤ Fintype.card E) :
    ∃ (σ : B ↪ Fin d × Fin n) (τ : Fin d × Fin n ↪ E), ∀ i, τ (σ i) = ι i := by
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin d × Fin n) by simpa using hb)
  obtain ⟨τ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d × Fin n) ≤ Fintype.card E by simpa using he)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (σ.trans τ) ι
    (σ.trans τ).injective ι.injective
  exact ⟨σ,τ.trans π.toEmbedding,hπ⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
/-- The comparison conditions on a fine public display which determines
the actual announcement. All bounds precede the setup, the placement,
the array rounding and the decoder. The joint estimate for local kernels
is retained at exactly the same depths. -/
theorem fine_comparison (m w u c : ℕ) (hm : 2 ≤ m) (hw : 3 ≤ w) (hmw : m ≤ w)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d N : ℕ) (F : Finset ℝ) (r₀ : ℝ → ↥F) (U : Finset (Fin n))
      (a : Fin m ↪ Role n d) (O : Finset (Role n d)),
      w ≤ n ∧ 0 < d ∧ max u c < N ∧ U.card = w ∧ O.card = w-m ∧
      Disjoint (univ.map a) O ∧ univ.map a ∪ O = FiniteScore.native d U ∧
      ∀ {k R D s l t : ℕ} {P E X B Z : Type} [Fintype P] [Fintype E] [Fintype X]
        [Fintype B] [Fintype Z] [Inhabited Z]
        (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (hf : Placed s f),
        l ≤ D → w = m + (2*s + l*m) → n ≤ Fintype.card P → d*n ≤ Fintype.card E →
        ∀ (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
          (ι : B ↪ E), Fintype.card B ≤ d*n → N ≤ t →
        ∀ (hu : u ≤ t) (hc : c ≤ t) (v : FiniteSetup k X), v.setup.Within C →
        ∀ (p : X → Fin k → X → ℝ) (hp : v.Marginals p) (r : ℝ → Z)
          (test : PhysicalTests k X),
        ∃ (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (j g L : ℕ),
          let mark := fun z x => (v.mixMark p b U r₀ z x,v.mixMark p b U r z x)
          let H := panel (t := t) e b mark O L
          let M := multiMarks ι hu v p r P
          max u c < j ∧ j ≤ g ∧ g ≤ L ∧ L < N ∧
          (∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2) ∧
          Positions k e U hs f l a O ∧
          (∀ q : Selection P E k R, O.map (restrictSample e q) = outsiders hs f l q) ∧
          (∃ σ : B ↪ Fin d × Fin n, ∀ (q : Selection P E k R) i,
            restrictSample e q (.inr (σ i)) = q.1 (.inr (ι i))) ∧
          PublicOn hs f l H ∧ Reads H (multiAnnouncement ι hu v p r hs f l) ∧
          posteriorGap ((channel v p t hp hP hk hs f hf l).refLaw v)
            (Native.publicBits f (selectDecoder f test) (Fin.castLE hc))
            (fun y => (vertices M hs f y.1,edges M f y.1)) H ≤ ε ∧
          TargetBits.JointVersions (v.mixProduct p b (univ.map a) (t+1))
            (v.mixSplit p b (univ.map a) O (t+1)) (a.trans b) (assignedTest test a) mark
            (O.map b) j g L ε := by
  obtain ⟨n,d,F,r₀,next,hn,hd,H⟩ := split_refined_intervals m w hm hw C ε hC hε
  obtain ⟨U,a,O,hU,hO,hdj,hfull⟩ := allocate_split_roles m w n d hmw hn
  obtain ⟨hN,hnext⟩ := H (max u c)
  refine ⟨n,d,next (max u c),F,r₀,U,a,O,hn,hd,by omega,hU,hO,hdj,hfull,?_⟩
  intro k R D s l t P E X B Z _ _ _ _ _ _ hs f hf hl hw' hP' hE hP hk ι hB ht hu hc
    v hv p hp r test
  obtain ⟨σ,τ,hτ⟩ := extend_addresses (n := n) (d := d) ι hB hE
  obtain ⟨e,pos,he⟩ := positions_exist (k := k) hs f hf hl a O U (by omega) hdj hfull hP' τ
  have hsize : Fintype.card (Role n d) ≤ k := by
    simp only [Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.add_le_add hP' hE).trans hk
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Role n d) ≤ Fintype.card (Fin k) by simpa using hsize)
  have hout (i) : a.trans b i ∉ O.map b := fun h =>
    disjoint_left.mp hdj (mem_map.mpr ⟨i,mem_univ _,rfl⟩) ((mem_map' b).mp h)
  let mark := fun z x => (v.mixMark p b U r₀ z x,v.mixMark p b U r z x)
  obtain ⟨j,g,L,hj,hg,hL,hLN,hjoint⟩ := hnext k hsize (t+1) (ht.trans t.le_succ)
    X v hv p hp b U (univ.map a) O (a.trans b) (assignedTest test a) (O.map b) _ mark
    (fun _ _ _ _ h => (Prod.mk.inj h).1) hU hfull (map_map _ _ _).symm (Subset.refl _) hout
  have hz (q : Selection P E k R) (i) :
      restrictSample e q (.inr (σ i)) = q.1 (.inr (ι i)) := by
    rw [(he q).2.2.2,hτ]
  have hm' : ∀ z x z' x', mark z x = mark z' x' →
      v.mixMark p b U r z x = v.mixMark p b U r z' x' :=
    fun _ _ _ _ h => (Prod.mk.inj h).2
  have ho := fun q => (he q).2.2.1
  have hul : u < L := by omega
  refine ⟨e,b,j,g,L,hj,hg,hL,hLN,fun q => (he q).1,pos,ho,⟨σ,hz⟩,
    panel_public hs f l O e b mark L ho,
    announcement_reads σ ι hu e b U v p r mark hm' hz hul hs f l a O pos (Subset.refl _),
    ?_,hjoint⟩
  exact records_gap hs f l a O e b test mark (fun q => ⟨(he q).1,(he q).2.1⟩) ho
    v p hp hP hk hf σ ι hu U r hm' hz pos hul (show c ≤ g by omega) hL (by omega) hjoint

end UniversalClique.Native.Table
