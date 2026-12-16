module

public import UniversalClique.TableCommon

/-!
# Uniform finite threshold for the common experiment

A sequence of exceptions with unbounded resources would contradict
the simultaneous search. Choose the three resource sizes before
choosing the alphabet, setup, or accuracy parameter.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Filter
open scoped Classical

variable {m : ℕ} {C τ ε : ℝ}

theorem uniform_common (hm : 2 ≤ m) (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ r : Reservoir, n ≤ r.R → n ≤ Fintype.card r.E → n ≤ r.t →
      r.v.setup.Within C → ∀ δ, r.v.Accurate δ →
      ∀ test : PhysicalTests r.k r.X, SymmetricTests test → Common r test m τ ε := by
  by_contra! h
  choose R hR hE ht hw δ ha test hs hf using fun i => h (m+i)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hg : Growing U R := by
    intro n
    filter_upwards [(eventually_ge_atTop n).filter_mono hU] with i hi
    have hn := hi.trans (Nat.le_add_left i m)
    exact ⟨hn.trans (hR i),hn.trans (hE i),hn.trans (ht i)⟩
  obtain ⟨i,hi⟩ := (common_array U R hm (fun i => (Nat.le_add_right m i).trans (hR i))
    hg test hs hC hτ hε hw ha).exists
  exact hf i hi

variable {k : ℕ} {X : Type} [Fintype X]

def resources (n : ℕ) (hk : 2*(n+1)+n ≤ k) (v : FiniteSetup k X)
    (p : X → Fin k → X → ℝ) (hp : v.Marginals p) : Reservoir where
  k := k
  R := n
  t := n
  X := X
  P := Fin (2*(n+1))
  E := Fin n
  v := v
  p := p
  hp := hp
  hP := by simp
  hk := by simpa using hk

/-- The same tests decode every sampled table in either branch. -/
def AccurateTests (r : Reservoir) (test : PhysicalTests r.k r.X) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ {s D : ℕ} (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R) (hf : Placed s f)
    (l : ℕ) (bit : Bool),
    let a := channel r.v r.p r.t r.hp r.hP r.hk hs f hf l
    (∑ y, a.law r.v bit y *
      (if pairBits f (selectDecoder f test) y = answer bit then 0 else 1)) ≤ 2 * δ

/-- From bounded cost and accuracy alone, obtain the sampled model,
joint split comparison and drift bounds on a common placement. -/
theorem finite_common (hm : 2 ≤ m) (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ k : ℕ, ∀ hk : 2*(n+1)+n ≤ k,
      ∀ (X : Type) [Fintype X] [Nonempty X] (v : FiniteSetup k X) (δ : ℝ),
        v.setup.Within C → v.Accurate δ →
        ∃ (p : X → Fin k → X → ℝ) (hp : v.Marginals p) (test : PhysicalTests k X),
          let r := resources n hk v p hp
          SymmetricTests test ∧ AccurateTests r test m δ ∧ Common r test m τ ε := by
  obtain ⟨n,h⟩ := uniform_common hm hC hτ hε
  refine ⟨n,?_⟩
  intro k hk X _ _ v δ hw ha
  obtain ⟨p,hp⟩ := v.has_marginals
  obtain ⟨test,hs,ht⟩ := symmetric_channel_pair_bits v ha
  let r := resources n hk v p hp
  refine ⟨p,hp,test,hs,?_,h r le_rfl (by simp [r,resources]) le_rfl hw δ ha test hs⟩
  intro s D hs f hf l bit
  exact ht (t := r.t) (P := r.P) (E := r.E) p hp r.hP r.hk hs f hf l hm bit

end UniversalClique.Native.Table
