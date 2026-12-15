module

public import UniversalClique.BranchBudget
public import UniversalClique.ColumnBudget
public import UniversalClique.FiniteExclusion
public import UniversalClique.PlanTests
public import UniversalClique.PoolKernels

/-!
# Uniform exclusion starting from two separate histories

All inputs are for a tested pool, two external pools, and a single
decoder. The conditions on one branch at a time refer only to its own
history and unweighted error. There is no input law conditional on both
histories, no comparison witness and no clipping parameter in the
statement. The application to a global array must supply the local
marginal identities and information bounds.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Disjoint

open Merge MergeUpper RelativeEntropy

/-- Local reference kernels and the two history laws. J can include a
partition and length. I indexes the tested pool. F indexes a bank of
outside arms. Each history has its own summary and observed columns. -/
structure Sources (J I V L P H T F A B : Type) [Fintype J] [Fintype V] [Fintype L]
    [Fintype P] [Fintype H] [Fintype F] [DecidableEq F] [Fintype A] [Fintype B] where
  w : J → ℝ
  prob : ∀ j, 0 ≤ w j
  norm : ∑ j, w j = 1
  pool : PoolKernels J I V L P
  first : External J I V H T F A B
  second : External J I V H T F A B

namespace Sources

variable {J I V L P H T F A B D E : Type} [Fintype J] [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype L] [Fintype P] [Fintype H] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] (b : Sources J I V L P H T F A B)

def plan : Plan J I (V × (I → L)) V L (CorePair.Record V I L P) H H (F → B) (F → B) :=
  ⟨b.w, b.prob, b.norm, b.pool.core, b.first.bank, b.second.bank⟩

abbrev Observed (I V L F B : Type) := Site (V × (I → L)) (F → B) (F → B)
abbrev Joint (I V L P F B : Type) := Pair (CorePair.Record V I L P) (F → B) (F → B)
abbrev Decoder (J I V L P F B : Type) :=
  Draw J I (CorePair.Record V I L P) → (F → B) × (F → B) → (F → B) × (F → B) → Bool

variable [Fintype T] [Fintype D] [Fintype E]
  (d : Decoder J I V L P F B)
  (r : LocalData J H I (Observed I V L F B) (Joint I V L P F B) D)
  (s : LocalData J H I (Observed I V L F B) (Joint I V L P F B) E)

/-- The original singleton laws are compared after integrating out
their histories. The two information budgets are imposed separately. -/
structure Bounds (C ε : ℝ) (R : ℕ) : Prop where
  zero : (b.plan.test₀ d).Budget r C ε R
  one : (b.plan.test₁ d).Budget s C ε R
  privacy : (∑ j, b.w j * ∑ i, tv ((b.plan.test₀ d).observed r j i)
    ((b.plan.test₁ d).observed s j i)) ≤ Fintype.card I * (1 / 4 : ℝ)
  history₀ : ∃ ρ, b.first.Reference ρ ∧ (∑ j, b.w j * kl (b.first.hist j) (ρ j)) ≤ 4 * C * R
  history₁ : ∃ ρ, b.second.Reference ρ ∧ (∑ j, b.w j * kl (b.second.hist j) (ρ j)) ≤ 4 * C * R

variable {b d r s} {C ε K : ℝ} {R : ℕ}

/-- Construct the common law and both comparisons. The size argument
of Feasible is the size of the tested pool itself. -/
theorem Bounds.feasible (h : b.Bounds d r s C ε R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hr : 0 < R) (hrn : R < Fintype.card I) :
    Feasible C K ε R (Fintype.card I) := by
  have hn : 1 < (Fintype.card I : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card I by omega)
  obtain ⟨ρ₀, hρ₀, hc₀⟩ := h.history₀
  obtain ⟨ρ₁, hρ₁, hc₁⟩ := h.history₁
  have v₀ := h.zero.toValid.increments hn
  have v₁ := h.one.toValid.increments hn
  let p := b.plan
  let x := (p.test₀ d).raw r
  let y := (p.test₁ d).raw s
  have v : (p.experiment x y K).Valid K := Plan.valid v₀ v₁ hK
  refine ⟨J, H, H, I, Observed I V L F B, V, L, Joint I V L P F B,
    Observed I V L F B × D, Observed I V L F B × E, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, p.experiment x y K, x, y, Plan.decode d,
    by linarith, v, Plan.valid₀ v₀ hK, Plan.valid₁ v₁ hK, h.privacy,
    h.zero.singleton, h.one.singleton, ?_, ?_⟩
  · exact Plan.comparison₀ v hn d (b.second.discard p.core)
      ((p.test₀_error d r K).symm.trans_le (h.zero.error_le hn hK))
      (b.second.cost_le p hρ₁ hC hr hrn hc₁)
  · exact Plan.comparison₁ v hn d (b.first.discard p.core)
      ((p.test₁_error d s K).symm.trans_le (h.one.error_le hn hK))
      (b.first.cost_le p hρ₀ hC hr hrn hc₀)

end Sources

open Sources

/-- Existence of finite local data before the merge, even allowing the
alphabets and kernels to depend on the cutoff and the pool size. -/
def Possible (C ε : ℝ) (R n : ℕ) : Prop :=
  ∃ (J I V L P H T F A B D E : Type) (_ : Fintype J) (_ : Fintype I) (_ : DecidableEq I)
    (_ : Fintype V) (_ : Fintype L) (_ : Fintype P) (_ : Fintype H) (_ : Fintype T)
    (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype A) (_ : Fintype B)
    (_ : Fintype D) (_ : Fintype E) (b : Sources J I V L P H T F A B)
    (d : Decoder J I V L P F B)
    (r : LocalData J H I (Observed I V L F B) (Joint I V L P F B) D)
    (s : LocalData J H I (Observed I V L F B) (Joint I V L P F B) E),
    Fintype.card I = n ∧ b.Bounds d r s C ε R

/-- For any fixed information budget the same positive error threshold
works for all large tested pools, all alphabets and all cutoffs in the
interval. A cutoff may be selected using the two original laws. -/
theorem eventual_exclusion (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℕ, 0 < R₀ ∧ ∃ M : ℕ, ∀ n ≥ M,
      4 * R₀ ≤ n ∧ ∀ R, R₀ ≤ R → R < 2 * R₀ → ¬ Possible C ε R n := by
  obtain ⟨K,ε,hK,hε,R₀,hr,M,hM⟩ := Merge.eventual_exclusion C hC
  refine ⟨ε,hε,R₀,hr,M,fun n hn => ?_⟩
  obtain ⟨hs,he⟩ := hM n hn
  refine ⟨hs,fun R h₀ h₁ => ?_⟩
  rintro ⟨J,I,V,L,P,H,T,F,A,B,D,E,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,d,r,s,rfl,h⟩
  exact he R h₀ h₁ (h.feasible hC (by linarith) (by omega) (by omega))

end UniversalClique.Disjoint
