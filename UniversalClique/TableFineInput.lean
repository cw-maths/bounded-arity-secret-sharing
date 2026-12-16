module

public import UniversalClique.TableRefinement
public import UniversalClique.TableDrift

/-!
# The fine repair inputs are bounded search competitors

The joint split estimate keeps two rounded marks. A single rounding
into the product alphabet recovers both, including the common case
where the address is invisible. The larger search observation then
determines the actual input used by the fine repair.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup
open scoped Classical

variable {m D s n d j g L : ℕ} {Y Z : Type} (r : Reservoir)
    (f : Slots m D ↪ Slots 1 r.R) (a : Fin m ↪ Role n d)
    (e : Layout n d r.R r.P r.E) (b : FiniteScore.Sample n d r.k)
    (test : PhysicalTests r.k r.X) (U : Finset (Fin n)) (ρ : ℝ → Y) (π : ℝ → Z)

local notation "joint" => fun w x => (r.v.mixMark r.p b U ρ w x,r.v.mixMark r.p b U π w x)
local notation "both" => r.v.mixMark r.p b U (fun y => (ρ y,π y))

private theorem separate (S : Finset (Fin m)) (L : ℕ) :
    Reads (localPanel (t := r.t) f a e b test both S L)
      (localPanel f a e b test joint S L) := by
  have hmap (w x) :
      (joint) w x = ((both w x).map Prod.fst,(both w x).map Prod.snd) := by
    simp only [mixMark,splitMark]
    split <;> rfl
  intro x y he
  refine (display_eq _).mpr fun g t ht => ?_
  have H := (display_eq _).mp he g t ht
  cases g
  · have h := Option.some.inj (congrArg Prod.fst H)
    exact Prod.ext (congrArg some ((hmap _ _).trans ((congrArg
      (fun z : Option (Y × Z) => (z.map Prod.fst,z.map Prod.snd)) h).trans (hmap _ _).symm))) rfl
  have h := congrArg Prod.snd H
  exact Prod.ext rfl h

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem fine_input [Fintype Y] [Fintype Z] (hs : s ≤ r.R) (hf : Placed s f)
    (l : ℕ) (O : Finset (Role n d)) (hdj : Disjoint (univ.map a) O)
    (hfull : univ.map a ∪ O = FiniteScore.native d U)
    (hU : 2 ≤ U.card) (hn : n ≤ Fintype.card r.P)
    (ha : ∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (ho : ∀ q : Selection r.P r.E r.k r.R, O.map (restrictSample e q) = outsiders hs f l q)
    (hj : j ≤ g) (hg : g ≤ L) (hL : L ≤ r.t) :
    ∃ (A : Candidate r m) (e' : Layout A.n A.d r.R r.P r.E),
      A.size = n + d*n + O.card + L + Fintype.card (Y × Z) ∧ A.Fits f e' ∧
      (∀ i, Reads (A.observe test f e' {i}) (siteView f a e b test joint g L i)) ∧
      ∀ i : Pairs m, Reads (A.observe test f e' (endpoints i))
        (pairView f a e b test joint j g L i) := by
  let A : Candidate r m := ⟨n,d,s,D,l,L,Y × Z,Unit,fun y => (ρ y,π y),fun _ => (),
    a,O,U,e,b,hs,f,hf,ha,hdj,hfull,hU,hn,panel_public hs f l O e b _ L ho⟩
  refine ⟨A,e,?_,ha,?_,?_⟩
  · simp [Candidate.size,A]
  · intro i x y h
    apply (site_eq_iff f a e b test joint hg (hL.trans r.t.le_succ) i x y).mp
    exact small_mono _ _ hg _ _ (separate r f a e b test U ρ π {i} L x y h)
  intro i x y h
  apply (pair_eq_iff f a e b test joint hj hg (hL.trans r.t.le_succ) i x y).mp
  exact small_mono _ _ (hj.trans hg) _ _ (separate r f a e b test U ρ π (endpoints i) L x y h)

end UniversalClique.Native.Table
