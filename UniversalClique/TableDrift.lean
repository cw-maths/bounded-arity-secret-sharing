module

public import UniversalClique.DecoderLimit
public import UniversalClique.TableChoice
public import UniversalClique.TableEnergy

/-!
# Choosing short local predictors before placing the array

Score each candidate at its own placement. When testing a refinement,
both candidates may be moved to any common target slots. The energy
comparison is on the product law, the drift bound on each actual law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore Filter
open scoped Classical

namespace Candidate

variable {r : Reservoir} {m D : ℕ} (A : Candidate r m)

def Fits (f : Slots m D ↪ Slots 1 r.R) (e : Layout A.n A.d r.R r.P r.E) : Prop :=
  ∀ q : Selection r.P r.E r.k r.R, A.a.trans (restrictSample e q) = keyTargets q.1 f q.2

def observe (test : PhysicalTests r.k r.X) (f : Slots m D ↪ Slots 1 r.R)
    (e : Layout A.n A.d r.R r.P r.E) (S : Finset (Fin m)) :=
  localPanel (t := r.t) f A.a e A.b test (r.v.mixMark r.p A.b A.U A.r₁) S A.L

end Candidate

variable {ι : Type*} (U : Ultrafilter ι) {m : ℕ} (hm : 2 ≤ m)
    (r : ι → Reservoir) (hR : ∀ i, m ≤ (r i).R)
    (tests : ∀ i, PhysicalTests (r i).k (r i).X)
    {C τ ε : ℝ} (hc : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε)
    {δ : ι → ℝ} (hw : ∀ i, (r i).v.setup.Within C) (ha : ∀ i, (r i).v.Accurate (δ i))

include hm hR hc hτ hε hw ha

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 650000 in
private theorem movable {J G : Type} [Fintype J] [Fintype G] (S : J → Finset (Fin m))
    (x : ∀ i {D : ℕ} (f : Slots m D ↪ Slots 1 (r i).R), J → (r i).Target f → G)
    (move : ∀ i (A : Candidate (r i) m) {D : ℕ} (f : Slots m D ↪ Slots 1 (r i).R)
      (e : Layout A.n A.d (r i).R (r i).P (r i).E), A.Fits f e → ∀ j y,
      energy (targetProduct f (r i).v (r i).p (r i).t (r i).P (r i).E)
        (atom (x i f j) y) (A.observe (tests i) f e (S j)) =
      energy (targetProduct A.f (r i).v (r i).p (r i).t (r i).P (r i).E)
        (atom (x i A.f j) y) (A.observe (tests i) A.f A.e (S j))) :
    ∃ (N : ℕ) (a : ∀ i, Candidate (r i) m), (∀ i, (a i).size ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ B : Candidate (r i) m, B.size ≤ L →
        ∀ {D : ℕ} (f : Slots m D ↪ Slots 1 (r i).R) e e', (a i).Fits f e → B.Fits f e' →
        DriftBound f (r i).v (r i).p (r i).hp (r i).hP (r i).hk (x i f)
          (fun j => (a i).observe (tests i) f e (S j))
          (fun j => B.observe (tests i) f e' (S j)) τ ε := by
  have hM : 0 ≤ FiniteSetup.targetCost C m :=
    add_nonneg (by positivity) (mul_nonneg BoundedArity.log_two_pos.le (by positivity))
  obtain ⟨η,hη,F⟩ := drift_budget J G _ τ ε hM hτ hε
  choose seed hs using fun i => Candidate.initial (r i) hm (hR i)
  let score := fun i (A : Candidate (r i) m) (y : J × G) =>
    energy (targetProduct A.f (r i).v (r i).p (r i).t (r i).P (r i).E)
      (atom (x i A.f y.1) y.2) (A.observe (tests i) A.f A.e (S y.1))
  obtain ⟨N,a,hN,H⟩ := prediction_limit U (fun _ => Candidate.size) seed hs score
    (fun i A y => atom_energy_bounds _ _ _ _ (targetProduct_nn _ _ _ _ (r i).hp)
      (targetProduct_sum _ _ _ _ (r i).hp (r i).hP (r i).hk)) hη
  refine ⟨N,a,hN,fun L => ?_⟩
  filter_upwards [H L] with i hi
  intro B hB D f e e' he he' T l g q hl hu hg hq b hd hf depth bit
  let v := r i
  let ρ := targetProduct f v.v v.p v.t v.P v.E
  have hp : ∀ z, 0 ≤ ρ z := targetProduct_nn _ _ _ _ v.hp
  have h1 : ∑ z, ρ z = 1 := targetProduct_sum _ _ _ _ v.hp v.hP v.hk
  have hmono (y : J × G) : score i (a i) y ≤ score i B y := by
    have hr : Reads (B.observe (tests i) f e' (S y.1)) ((a i).observe (tests i) f e (S y.1)) :=
      fun z w h => hl y.1 z w (hu y.1 z w h)
    unfold score
    rw [← move i _ f e he,← move i _ f e' he',← sub_nonneg,← step _ _ _ _ hp hr]
    exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
  let test := fun K : v.Target f → ℝ =>
    ∑ z, (channel v.v v.p v.t v.hp v.hP v.hk hd f hf depth).law v.v bit z * K (targetData f z)
  refine F _ _ _ _ ρ test (x i f) (fun j => (a i).observe (tests i) f e (S j))
    (fun j => B.observe (tests i) f e' (S j)) l g q hp h1
    (fun _ hK => channel_target_cost f v.v v.p v.t v.hp v.hP v.hk hd hf depth
      hc (hw i) (ha i) hm hK bit) ?_ hl hu hg hq
  intro j y
  unfold ρ v
  rw [move i _ f e' he',move i _ f e he]
  exact hi B hB hmono (j,y)

set_option synthInstance.maxSize 4096 in
/-- Choose once for all later bounded pair refinements and target slots. -/
theorem pair_search :
    ∃ (N : ℕ) (a : ∀ i, Candidate (r i) m), (∀ i, (a i).size ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ B : Candidate (r i) m, B.size ≤ L →
        ∀ {D : ℕ} (f : Slots m D ↪ Slots 1 (r i).R) e e', (a i).Fits f e → B.Fits f e' →
        DriftBound f (r i).v (r i).p (r i).hp (r i).hP (r i).hk
          (fun j : Pairs m => targetPairBit f (tests i) j.val)
          (fun j => (a i).observe (tests i) f e (endpoints j))
          (fun j => B.observe (tests i) f e' (endpoints j)) τ ε := by
  refine movable U hm r hR tests hc hτ hε hw ha endpoints
    (fun i _ f j => targetPairBit f (tests i) j.val) ?_
  intro i A D f e he j y
  unfold Candidate.observe
  rw [pair_energy f A.a e A.b (tests i) _ he _ _ (r i).hP (r i).hk,
    pair_energy A.f A.a A.e A.b (tests i) _ A.ha _ _ (r i).hP (r i).hk]

set_option synthInstance.maxSize 4096 in
/-- After fixing the mixed history length, choose the site predictors.
The two layouts need not agree on the synthetic or outside positions. -/
theorem site_search {c : ℕ} (ht : ∀ i, SymmetricTests (tests i)) (htc : ∀ i, c ≤ (r i).t) :
    ∃ (N : ℕ) (a : ∀ i, Candidate (r i) m), (∀ i, (a i).size ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ B : Candidate (r i) m, B.size ≤ L →
        ∀ {D : ℕ} (f : Slots m D ↪ Slots 1 (r i).R) e e', (a i).Fits f e → B.Fits f e' →
        DriftBound f (r i).v (r i).p (r i).hp (r i).hP (r i).hk
          (bothBits f (tests i) c)
          (fun j => (a i).observe (tests i) f e {j})
          (fun j => B.observe (tests i) f e' {j}) τ ε := by
  refine movable U hm r hR tests hc hτ hε hw ha (fun i : Fin m => {i})
    (fun i _ f => bothBits f (tests i) c) ?_
  intro i A D f e he j y
  unfold Candidate.observe
  rw [site_energy f A.a e A.b (tests i) _ he _ _ (r i).hP (r i).hk (ht i) (htc i),
    site_energy A.f A.a A.e A.b (tests i) _ A.ha _ _ (r i).hP (r i).hk (ht i) (htc i)]

end UniversalClique.Native.Table
