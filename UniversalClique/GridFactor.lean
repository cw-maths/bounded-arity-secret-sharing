module

public import UniversalClique.GridAdaptive
public import UniversalClique.GridEncode
public import UniversalClique.GridSample
public import UniversalClique.KernelForget

/-!
# Finite factorization of projected edges with full records

One prefix works for all prescribed tests, including different choices
of projected status. The retained observation can use both full endpoint
records and the entire array on an additional fixed number of roles.
The prediction uses only the two projected records on the prefix.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore RelativeEntropy

variable {R : ℕ} {Ω Y A : Type} [Fintype Ω] [Fintype A]

def records (m : Marks 1 R Ω Y) (t : ℕ) (z : Ω) :=
  (rowPrefix m t z,colPrefix m t z)

/-- Replace the edge by its prediction while keeping the actual full
records or any joint finite observation determined by those records. -/
def Projected (p : Ω → ℝ) (m : Marks 1 R Ω Y) (φ : Y → A) (d q : ℕ) (ε : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (u : Ω → U), Reads (records m (d+q)) u →
    MergeUpper.tv (marginal p (fun z => (φ (edge m 0 0 z),u z)))
      (fun w => marginal (fun z => p z *
        kernel p (φ ∘ edge m 0 0) (view m 0 0 d) z w.1) u w.2) ≤ ε

/-- The number of extra roles can be any prescribed function of the
chosen depth, including a further sampling budget at that depth. -/
theorem full_span (J Y A : Type) [Fintype J] [Fintype Y] [Fintype A]
    (e : ℕ) (q : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : J → Marks 1 R Ω Y) (φ : J → Y → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ j, Grid.Exchangeable p (m j)) →
      ∃ d : ℕ, e ≤ d ∧ d + q d ≤ N ∧ ∀ j, Projected p (m j) (φ j) d (q d) ε := by
  obtain ⟨N,hN,H⟩ := adaptive_span J A (Record Y) e q ε hε
  refine ⟨N,hN,?_⟩
  intro R hR Ω _ p m φ hp hp1 hs
  obtain ⟨d,hd,hq,ht⟩ := H R hR Ω Y p m φ hp hp1 hs
  refine ⟨d,hd,hq,?_⟩
  intro j U _ u hu
  have hh := ht j (Record Y R) (encode (m j) (d+q d)) (colPrefix (m j) (d+q d))
    (encode_reads _ _) (fun _ _ h => h)
  refine forget_tv p (φ j ∘ edge (m j) 0 0) (view (m j) 0 0 d)
    (fun z => (encode (m j) (d+q d) z,colPrefix (m j) (d+q d) z)) u ?_ ε hh
  intro x y h
  have hcol := congrArg Prod.snd h
  exact hu x y (Prod.ext (read_encode _ _ (hq.trans hR) x y (congrArg Prod.fst h))
    hcol)

theorem full_records (J Y A : Type) [Fintype J] [Fintype Y] [Fintype A]
    (e q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : J → Marks 1 R Ω Y) (φ : J → Y → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ j, Grid.Exchangeable p (m j)) →
      ∃ d : ℕ, e ≤ d ∧ d + q ≤ N ∧ ∀ j, Projected p (m j) (φ j) d q ε :=
  full_span J Y A e (fun _ => q) ε hε

/-- A single uniform injection of the role labels instantiates the
exchangeability assumption for every member of the family. -/
theorem sampled_records (J Y A : Type) [Fintype J] [Fintype Y] [Fintype A]
    (e q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (P W : Type) [Fintype P] [DecidableEq P] [Fintype W]
      (p : W → ℝ) (m : J → W → Finset (P × Bool) → Finset (P × Bool) → Y)
      (φ : J → Y → A), 2 * ((R+1)*1) ≤ Fintype.card P →
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      ∃ d : ℕ, e ≤ d ∧ d + q ≤ N ∧
        ∀ j, Projected (uniform 1 R P p) (sampleMarks (m j)) (φ j) d q ε := by
  obtain ⟨N,hN,H⟩ := full_records J Y A e q ε hε
  refine ⟨N,hN,?_⟩
  intro R hR P W _ _ _ p m φ hP hp hp1
  exact H R hR _ (uniform 1 R P p) (fun j => sampleMarks (m j)) φ (uniform_nn p hp)
    (uniform_sum p hp1 hP) (fun j => uniform_exchangeable 1 R p (m j))

end UniversalClique.Grid
