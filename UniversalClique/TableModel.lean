module

public import UniversalClique.TableGap

/-!
# Native array model with the public decoder list retained

The split reference keeps the true joint law of the announcement and
probe list. The approximating kernels depend on the announcement alone.
The array sampling threshold is fixed before the later outside count.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore RelativeEntropy Filter ArmRepair ArrayModel
open scoped Classical

/-- Change finite enumerations when specializing the sampling theorem
from abstract mark alphabets to finite ordinal alphabets. -/
private theorem model_instances {W H V F A L B : Type} {m : ℕ}
    {w₀ : Fintype W} {h₀ : Fintype H}
    {v₀ : Fintype V} {f₀ : Fintype F} {a₀ : Fintype A} {l₀ : Fintype L} {b₀ : Fintype B}
    [w₁ : Fintype W] [h₁ : Fintype H] [v₁ : Fintype V] [f₁ : Fintype F]
    [a₁ : Fintype A] [l₁ : Fintype L] [b₁ : Fintype B]
    {p : W → ℝ} {h : W → H} {v : W → Fin m → V} {g : V → F}
    {y : W → Pair m → Mark A L} {pub : A → B} {dummy : A} {ε : ℝ}
    (hm : @Models W H V F A L B w₀ h₀ v₀ f₀ a₀ l₀ b₀ m p h v g y pub dummy ε) :
    Models p h v g y pub dummy ε := by
  rw [Subsingleton.elim w₀ w₁,
    Subsingleton.elim h₀ h₁,
    Subsingleton.elim v₀ v₁,
    Subsingleton.elim f₀ f₁,
    Subsingleton.elim a₀ a₁,
    Subsingleton.elim l₀ l₁,
    Subsingleton.elim b₀ b₁] at hm
  exact hm

section

variable {Ω W H V F A L B G : Type}
    [Fintype Ω] [Fintype W] [Fintype H] [Fintype V] [Fintype F]
    [Fintype A] [Fintype L] [Fintype B] [Fintype G] {m : ℕ}

def ProbedModel (p : Ω → ℝ) (w : Ω → W) (h : W → H) (v : W → Fin m → V)
    (g : V → F) (y : W → Pair m → Mark A L) (pub : A → B) (dummy : A)
    (u : Ω → G) (δ : ℝ) : Prop :=
  let K := announced h v g y pub
  ∃ k : Announced m H F B → Kernels m V A L, (∀ t, (k t).dummy = dummy) ∧
    err p (fun z => (k (K (w z))).draw (v (w z)) (y (w z)))
      (fun z => (u z,K (w z))) (fun t => (k t.2).law) ≤ δ

private theorem combine_model {p : Ω → ℝ} {w : Ω → W} {h : W → H} {v : W → Fin m → V}
    {g : V → F} {y : W → Pair m → Mark A L} {pub : A → B} {dummy : A} {ε : ℝ}
    (hm : Models (marginal p w) h v g y pub dummy ε)
    (hp : ∀ z, 0 ≤ p z) (u : Ω → G)
    (hg : posteriorGap p u (fun z => (v (w z),y (w z))) (announced h v g y pub ∘ w) ≤ 2*ε) :
    ProbedModel p w h v g y pub dummy u (3*ε) := by
  obtain ⟨k,hd,hk⟩ := hm.with_probes hp u
  refine ⟨k,hd,hk.trans ?_⟩
  exact (add_le_add_left hg ε).trans_eq (by ring)

end

variable {m c N : ℕ} (r : Reservoir) (test : PhysicalTests r.k r.X) (hc : c ≤ r.t)
    (ρ : ℝ → Fin (N+1)) (ε : ℝ)

set_option synthInstance.maxSize 4096 in
def Achieved (m Q : ℕ) (j : Fin (N+1) ↪ r.E) (hu : N+1 ≤ r.t) : Prop :=
  ∃ (s D : ℕ) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R) (hf : Placed s f) (l : ℕ),
    let a := channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
    let M := multiMarks j hu r.v r.p ρ r.P
    N+1 ≤ s ∧ s+(D+1)*m ≤ Q ∧ l < D ∧
    ProbedModel (a.refLaw r.v) Prod.fst (history M hs f l) (vertices M hs f)
      (fun x => x false) (edges M f) Prod.fst default
      (Native.publicBits f (selectDecoder f test) (Fin.castLE hc)) ε ∧
    ∀ γ, r.v.Accurate γ → ∀ bit, marginal (a.law r.v bit) Prod.fst =
      marginal (a.refLaw r.v) Prod.fst

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 450000 in
theorem sampled_probes {ι : Type*} (U : Ultrafilter ι) (R : ι → Reservoir)
    (hm : 2 ≤ m) (hR : ∀ i, m ≤ (R i).R) (hg : Growing U R)
    (tests : ∀ i, PhysicalTests (R i).k (R i).X) (probes : ∀ i, c ≤ (R i).t)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hw : ∀ i, (R i).v.setup.Within C)
    {M₀ : ℕ} (extra : ι → ℝ → Fin (M₀+1)) :
    ∃ (N Q : ℕ) (ρ : ι → ℝ → Fin (N+1)) (π : ι → Fin (N+1) → Fin (M₀+1)),
      M₀ ≤ N ∧ (∀ i, π i ∘ ρ i = extra i) ∧
      ∀ᶠ i in U, N+1 ≤ (R i).t ∧ N+1 ≤ Fintype.card (R i).E ∧
        ∀ (j : Fin (N+1) ↪ (R i).E) (hu : N+1 ≤ (R i).t),
          Achieved (R i) (tests i) (probes i) (ρ i) (3*ε) m Q j hu := by
  obtain ⟨N,rounding,π,hN,hπ,H⟩ := announcement_gap U R hm hR hg tests probes hC hε hw extra
  obtain ⟨Q,hQ,hsample⟩ := multi_split_array m (N+1) (N+1) (Fin (N+1)) (Fin (N+1)) ε hε
  refine ⟨N,Q,rounding,π,hN,hπ,?_⟩
  filter_upwards [H (m + 2*Q),hg Q] with i hi hres
  refine ⟨by omega,by omega,?_⟩
  intro j hu
  let r := R i
  obtain ⟨s,D,hs,f,hf,l,hmin,hmax,hout,hl,hmodel,hactual⟩ :=
    hsample r.R hres.1 r.P r.E r.hP r.k r.hk r.X r.v r.p r.hp (rounding i) j r.t hu
  have hgap := hi (m + (2*s+l*m)) (mem_Icc.mpr ⟨by omega,by omega⟩)
    hs f hf l hl.le hmin rfl j hu
  let a := channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
  have nn (z) : 0 ≤ a.refLaw r.v z := sum_nonneg fun q _ => mul_nonneg (a.nn q)
    (push_nn (a.K q) _ (a.knn q) (split_nn _ (r.v.original_nn (a.T q) (a.B q))) z)
  refine ⟨s,D,hs,f,hf,l,hmin,hmax,hl,?_,hactual⟩
  have hm' := model_instances hmodel
  refine combine_model hm' nn (Native.publicBits f (selectDecoder f (tests i))
    (Fin.castLE (probes i))) ?_
  unfold PublicGap at hgap
  exact gap_instances hgap

end UniversalClique.Native.Table
