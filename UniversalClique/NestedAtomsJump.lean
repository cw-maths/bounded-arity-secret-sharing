module

public import UniversalClique.NestedAtoms

/-!
# Nested stabilization with a prescribed final interval

Pass to the subsequence of observation depths obtained by iterating a
strictly advancing function. This reserves space for additional searches
after both the pair depth and site depth have been chosen.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

private theorem reads_iter {Ω H : Type} (h : ℕ → Ω → H)
    (hr : ∀ i, Reads (h (i+1)) (h i)) {i j : ℕ} (hij : i ≤ j) : Reads (h j) (h i) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ he => he
  | succ j _ ih => exact fun x y he => ih x y (hr j x y he)

theorem nested_atoms_jump (J K A : Type) [Fintype J] [Fintype K] [Fintype A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] (ε : ℝ) (hε : 0 < ε)
    (δ : ℕ → ℝ) (hδ : ∀ d, 0 < δ d) (next : ℕ → ℕ) (hn : ∀ k, k < next k) :
    ∃ D : ℕ, 0 < D ∧ ∀ (Ω H L : Type) [Fintype Ω] (p : Ω → ℝ)
      (x : J → Ω → A) (y : ∀ d, K → Ω → B d) (h : J → ℕ → Ω → H) (l : K → ℕ → Ω → L),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      (∀ i d, Reads (h i (d+1)) (h i d)) → (∀ i d, Reads (l i (d+1)) (l i d)) →
      ∃ d k : ℕ, d ≤ k ∧ next k ≤ D ∧
        (∀ i a, Real.sqrt (energy p (atom (x i) a) (h i (next k)) -
          energy p (atom (x i) a) (h i d)) ≤ ε) ∧
        (∀ i b, Real.sqrt (energy p (atom (y d i) b) (l i (next k)) -
          energy p (atom (y d i) b) (l i k)) ≤ δ d) := by
  let a : ℕ → ℕ := Nat.rec 0 (fun _ b => next b)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun j => hn (a j)
  obtain ⟨D,hD,F⟩ := nested_atoms J K A (fun d => B (a d)) ε hε
    (fun d => δ (a d)) (fun d => hδ (a d))
  refine ⟨a D,ha hD,?_⟩
  intro Ω H L _ p x y h l hp hp1 hr hl
  obtain ⟨d,k,hd,hk,hx,hy⟩ := F Ω H L p x (fun d => y (a d))
    (fun i d => h i (a d)) (fun i d => l i (a d)) hp hp1
    (fun i d => reads_iter _ (hr i) (hn (a d)).le)
    (fun i d => reads_iter _ (hl i) (hn (a d)).le)
  exact ⟨a d,a k,ha.monotone hd,ha.monotone (Nat.succ_le_of_lt hk),hx,hy⟩

end UniversalClique.FiniteScore
