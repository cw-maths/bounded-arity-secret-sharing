module

public import UniversalClique.TableMatch

/-!
# Selecting one array and two local predictors

The pair search fixes a history length for the site search. Their
roundings and size bounds enter the public search jointly. The fine
split comparison is chosen only after obtaining the array budget.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore RelativeEntropy Filter
open scoped Classical

variable {α : Type*} {m c d N : ℕ} {C τ ε : ℝ} (U : Ultrafilter α) (R : α → Reservoir)

/-- Reindex only outside a large set. This supplies the pointwise
resource bounds needed for dependent types at the next search. -/
private theorem enough (hg : Growing U R) (n : ℕ) :
    ∃ j : α → α, (∀ i, n ≤ (R (j i)).t) ∧ (∀ᶠ i in U, j i = i) ∧
      Tendsto j U U := by
  obtain ⟨i₀,h₀⟩ := (hg n).exists
  let j := fun i => if n ≤ (R i).t then i else i₀
  have he : ∀ᶠ i in U, j i = i := (hg n).mono fun i h => ite_eq_left h.2.2
  refine ⟨j,fun i => ?_,he,tendsto_id.congr' (he.mono fun _ h => h.symm)⟩
  unfold j
  split
  · assumption
  exact h₀.2.2

private theorem pack {r : Reservoir} (A B : Candidate r m)
    (hA : A.size ≤ d) (hB : B.size ≤ d) :
    ∃ (ρ : ℝ → Fin (d*(d+1)+d+1)) (π : Fin (d*(d+1)+d+1) → A.Y)
      (ψ : Fin (d*(d+1)+d+1) → B.Y), π ∘ ρ = A.r₁ ∧ ψ ∘ ρ = B.r₁ := by
  obtain ⟨ρ₀,π₀,_,_,h₀,_,_⟩ := A.encode hA (show d*(0+1) ≤ d by simp) (fun _ => 0)
  obtain ⟨ρ,ψ,_,π,hh,_,hp⟩ := B.encode hB (Nat.le_add_right (d*(d+1)) d) ρ₀
  exact ⟨ρ,π₀ ∘ π,ψ,by rw [Function.comp_assoc,hp,h₀],hh⟩

set_option synthInstance.maxSize 4096 in
/-- One placement with the sampled reference model and simultaneous
drift estimates. The candidate sizes bound the required role counts,
short panel depths, and the number of synthetic addresses. -/
def Common (r : Reservoir) (test : PhysicalTests r.k r.X) (m : ℕ) (τ ε : ℝ) : Prop :=
  ∃ (c d N : ℕ) (A B : Candidate r m) (ρ : ℝ → Fin (N+1))
    (π : Fin (N+1) → A.Y) (ψ : Fin (N+1) → B.Y)
    (ι : Fin (N+1) ↪ r.E) (hu : N+1 ≤ r.t) (hd : d ≤ r.t)
    (s D : ℕ) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R) (hf : Placed s f) (l : ℕ),
    let a := channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
    let M := multiMarks ι hu r.v r.p ρ r.P
    A.size ≤ c ∧ c ≤ d ∧ B.size ≤ d ∧ d ≤ N ∧ N+1 ≤ s ∧ l < D ∧
    π ∘ ρ = A.r₁ ∧ ψ ∘ ρ = B.r₁ ∧
    ProbedModel (a.refLaw r.v) Prod.fst (history M hs f l) (vertices M hs f)
      (fun x => x false) (edges M f) Prod.fst default
      (Native.publicBits f (selectDecoder f test) (Fin.castLE hd)) (3*ε) ∧
    (∀ γ, r.v.Accurate γ → ∀ bit, marginal (a.law r.v bit) Prod.fst =
      marginal (a.refLaw r.v) Prod.fst) ∧
    Matched test A B τ ε c d ρ ι hs f l

variable (hm : 2 ≤ m) (hR : ∀ i, m ≤ (R i).R) (hg : Growing U R)
    (tests : ∀ i, PhysicalTests (R i).k (R i).X) (ht : ∀ i, SymmetricTests (tests i))
    (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε) (hw : ∀ i, (R i).v.setup.Within C)

include hm hR hg ht hC hε hw

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 700000 in
private theorem assemble (hcd : c ≤ d) (hd : ∀ i, d ≤ (R i).t)
    (A B : ∀ i, Candidate (R i) m) (hA : ∀ i, (A i).size ≤ c) (hB : ∀ i, (B i).size ≤ d)
    (hst : ∀ K, ∀ᶠ i in U, Stable (tests i) (A i) (B i) τ ε c K) :
    ∀ᶠ i in U, Common (R i) (tests i) m τ ε := by
  choose extra π ψ hp hq using fun i => pack (A i) (B i) ((hA i).trans hcd) (hB i)
  obtain ⟨N,Q,ρ,φ,hN,hφ,H⟩ := sampled_probes U R hm hR hg tests hd hC hε hw extra
  have hM := matched_counts τ ε U R hm hg tests ht hcd A B hC hε hw hst ρ Q
  filter_upwards [H,hM] with i hi hmatch
  obtain ⟨hu,hE,hsample⟩ := hi
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (N+1)) ≤ Fintype.card (R i).E by simpa)
  obtain ⟨s,D,hs,f,hf,l,hmin,hmax,hl,hmodel,hactual⟩ := hsample ι hu
  refine ⟨c,d,N,A i,B i,ρ i,π i ∘ φ i,ψ i ∘ φ i,ι,hu,hd i,s,D,hs,f,hf,l,
    hA i,hcd,hB i,by omega,hmin,hl,?_,?_,hmodel,hactual,?_⟩
  · rw [Function.comp_assoc,hφ,hp]
  · rw [Function.comp_assoc,hφ,hq]
  have hlm := Nat.mul_le_mul_right m (show l ≤ D+1 by omega)
  exact hmatch (m+(2*s+l*m)) (mem_Icc.mpr ⟨by omega,by omega⟩) hs f hf l hl.le hmin rfl ι

include hτ in
set_option maxHeartbeats 900000 in
/-- The two local searches and the public model can all be used
on the same finite experiment for almost all indices of the ultrafilter. -/
theorem common_array {δ : α → ℝ} (ha : ∀ i, (R i).v.Accurate (δ i)) :
    ∀ᶠ i in U, Common (R i) (tests i) m τ ε := by
  obtain ⟨c,A,hA,hpair⟩ := pair_search U hm R hR tests hC hτ hε hw ha
  obtain ⟨j,hc,ej,tj⟩ := enough U R hg c
  obtain ⟨b,B,hB,hsite⟩ := site_search U hm (R ∘ j) (fun i => hR (j i))
    (fun i => tests (j i)) hC hτ hε (fun i => hw (j i))
    (δ := δ ∘ j) (fun i => ha (j i)) (fun i => ht (j i)) hc
  let d := max c b
  obtain ⟨k,hd,ek,tk⟩ := enough U (R ∘ j) (fun n => tj.eventually (hg n)) d
  let q := j ∘ k
  have eq : ∀ᶠ i in U, q i = i := by
    filter_upwards [ej,ek] with i h₁ h₂
    exact (congrArg j h₂).trans h₁
  have tq := tj.comp tk
  have hd' : ∀ i, d ≤ (R (q i)).t := hd
  have H := assemble (τ := τ) U (R ∘ q) hm (fun i => hR (q i)) (fun n => tq.eventually (hg n))
    (fun i => tests (q i)) (fun i => ht (q i)) hC hε (fun i => hw (q i))
    (le_max_left c b) hd' (fun i => A (q i)) (fun i => B (k i))
    (fun i => hA (q i)) (fun i => (hB (k i)).trans (le_max_right c b))
  have hst : ∀ K, ∀ᶠ i in U, Stable (tests (q i)) (A (q i)) (B (k i)) τ ε c K := by
    intro K
    filter_upwards [tq.eventually (hpair K),tk.eventually (hsite K)] with i hp hs
    intro T hT D f e e' he he'
    exact ⟨hp T hT f e e' he he',fun b hb => hs T hT f b e' hb he'⟩
  filter_upwards [H hst,eq] with i hi he
  change Common (R (q i)) (tests (q i)) m τ ε at hi
  rw [he] at hi
  exact hi

end UniversalClique.Native.Table
