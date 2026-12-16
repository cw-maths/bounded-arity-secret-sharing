module

public import UniversalClique.PhysicalPredictors
public import UniversalClique.JointDecoderRepair

/-!
# A common choice of decoder and stability depths for a fixed outside count

First fix the rounded native marks. The split argument can now start
above any prescribed number of rows, with a bound independent of the
setup. Use that bound as the jump in the actual-branch energy search.
The site histories in the second search have the shorter pair depth.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {n m d k R D t : ℕ} {P E X Y : Type}

def localPanel (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (S : Finset (Fin m)) (c : ℕ) (z : TargetData f k t X P E) :=
  small (Replica.read (marks (a.trans b) (assignedTest test a) mark)) (S.map (a.trans b)) c
    (embedTarget f e b (nativeRows t) z)

/-- Keep both orientations. A pair's small display can contain either
orientation of a mixed decoder entry. -/
def twoWay (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (c : ℕ) (i : Fin m) (z : TargetData f k t X P E) :=
  TargetBits.site (a.trans b) (assignedTest test a) c i (embedTarget f e b (nativeRows t) z)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
theorem stable_split (m w : ℕ) (hm : 2 ≤ m) (hmw : m ≤ w) (hw : 3 ≤ w)
    (C τ ε : ℝ) (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (U : Finset (Fin n))
      (a : Fin m ↪ Role n d) (B : Finset (Role n d)) (N : ℕ),
      w ≤ n ∧ 0 < d ∧ U.card = w ∧ B.card = w-m ∧ Disjoint (univ.map a) B ∧
      univ.map a ∪ B = FiniteScore.native d U ∧ 0 < N ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X)
        {δ : ℝ}, v.setup.Within C → v.Accurate δ → ∃ test : PhysicalTests k X, SymmetricTests test ∧
      ∀ {D R t : ℕ} {P E : Type} [Fintype P] [Fintype E] (f : Slots m D ↪ Slots 1 R)
        (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
        (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
        (e : Layout n d R P E) (b : FiniteScore.Sample n d k), N ≤ t →
        let panel := localPanel (t := t) f a e b test (v.mixMark p b U r)
        ∃ c j u g l h : ℕ,
          c ≤ j ∧ j < u ∧ u ≤ g ∧ g ≤ l ∧ l < h ∧ h ≤ N ∧
          JointVersions (v.mixProduct p b (univ.map a) (t+1))
            (v.mixSplit p b (univ.map a) B (t+1)) (a.trans b) (assignedTest test a)
            (v.mixMark p b U r) (B.map b) u g l ε ∧
          DriftBound f v p hp hP hk (fun i : Pairs m => targetPairBit f test i.val)
            (fun i => panel (endpoints i) c) (fun i => panel (endpoints i) h) τ ε ∧
          DriftBound f v p hp hP hk (twoWay f a e b test c)
            (fun i => panel {i} j) (fun i => panel {i} h) τ ε ∧
          ∀ {s : ℕ} (hs : s ≤ R) (hf : Placed s f) (depth : ℕ) (bit : Bool),
            (∑ y, (channel v p t hp hP hk hs f hf depth).law v bit y *
              (if pairBits f (selectDecoder f test) y = answer bit then 0 else 1)) ≤ 2 * δ := by
  obtain ⟨n,d,L,r,next,hn,hd,H⟩ := split_decoder_intervals m w hm hw C ε hC hε
  obtain ⟨U,a,B,hU,hB,hdj,hfull⟩ := allocate_split_roles m w n d hmw hn
  obtain ⟨N,hN,W⟩ := channel_decoder_window m hm (Pairs m) (Fin m) Bool (Site (Fin m))
    C τ ε hC hτ hε next (fun i => Nat.lt_trans (Nat.lt_succ_self _) (H i).1)
  refine ⟨n,d,L,r,U,a,B,N,hn,hd,hU,hB,hdj,hfull,hN,?_⟩
  intro k hsize X _ v δ hc ha
  obtain ⟨test,hsym,htest⟩ := symmetric_channel_pair_bits v ha
  refine ⟨test,hsym,?_⟩
  intro D R t P E _ _ f p hp hP hk e b ht panel
  have hmono (S) (i : ℕ) : Reads (panel S (i+1)) (panel S i) :=
    fun z y he => small_mono _ _ (Nat.le_succ i) _ _ he
  obtain ⟨c,j,hcj,hj,hpair,hsite⟩ := W f v p hp hP hk hc ha
    (fun i : Pairs m => targetPairBit f test i.val) (twoWay f a e b test)
    (fun i => panel (endpoints i)) (fun i => panel {i})
    (fun _ => hmono _) (fun _ => hmono _)
  have hs (i) : a.trans b i ∉ B.map b := by
    intro hi
    exact disjoint_left.mp hdj (mem_map.mpr ⟨i,mem_univ _,rfl⟩) ((mem_map' b).mp hi)
  obtain ⟨u,g,l,hu,hug,hgl,hl,hjoint⟩ := (H j).2 k hsize (t+1)
    (hj.trans (ht.trans t.le_succ)) X v hc p hp b U (univ.map a) B (a.trans b)
    (assignedTest test a) (B.map b) hU hfull (map_map _ _ _).symm (Subset.refl _) hs
  exact ⟨c,j,u,g,l,next j,hcj,hu,hug,hgl,hl,hj,hjoint,hpair,hsite,
    fun hs hf depth bit => htest p hp hP hk hs f hf depth hm bit⟩

end UniversalClique.Native
