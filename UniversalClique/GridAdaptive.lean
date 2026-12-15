module

public import UniversalClique.GridBlock
public import UniversalClique.GridRefinement
public import UniversalClique.GridRecords
public import UniversalClique.KernelRefinement

/-!
# Growing endpoint alphabets and several simultaneous projections

Freeze the projections on a common reservoir prefix. Full endpoint
tests may use additional roles outside that prefix. The fresh grid
size can depend on the entire frozen alphabet. Coarsening its
predictor back to the common prefix costs only the energy increment
for each edge atom, independently of the endpoint alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset FiniteScore RelativeEntropy
open scoped Classical

/-- The number of extra roles can be any prescribed function of the
chosen depth, including a further sampling budget at that depth. -/
theorem adaptive_span (J A : Type) [Fintype J] [Fintype A]
    (B : ℕ → Type) [∀ t, Fintype (B t)] (e : ℕ) (q : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (Ω Y : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : J → Marks 1 R Ω Y) (φ : J → Y → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ j, Grid.Exchangeable p (m j)) →
      ∃ d : ℕ, e ≤ d ∧ d + q d ≤ N ∧ ∀ j (C : Type) [Fintype C] (u : Ω → B (d+q d)) (v : Ω → C),
        Reads (rowPrefix (m j) (d+q d)) u → Reads (colPrefix (m j) (d+q d)) v →
        MergeUpper.tv (marginal p (fun z => (φ j (edge (m j) 0 0 z),u z,v z)))
          (fun w => marginal (fun z => p z *
            kernel p (φ j ∘ edge (m j) 0 0) (view (m j) 0 0 d) z w.1)
              (fun z => (u z,v z)) w.2) ≤ ε := by
  let δ := ε / ((Fintype.card A : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : ε/2 + (Fintype.card A : ℝ) * δ / 2 ≤ ε := by
    have he : ((Fintype.card A : ℝ)+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  choose n D hn _ H using fun t => fresh_grid A (B t) (ε/2) (half_pos hε)
  let length (t : ℕ) := (D t + 1) * n t
  let next (r : ℕ) := r + q (e+r) + length (e+r+q (e+r))
  have hnxt (r : ℕ) : r < next r := by
    have hpos : 0 < length (e+r+q (e+r)) := Nat.mul_pos (Nat.succ_pos _) (hn _)
    unfold next
    omega
  obtain ⟨N,hN,K⟩ := stable_jump (Fintype.card (J × A)) δ hδ next hnxt
  refine ⟨e+N,by omega,?_⟩
  intro R hR Ω Y _ p m φ hp hp1 hs
  let X (b : J × A) := atom (φ b.1 ∘ edge (m b.1) 0 0) b.2
  let h (b : J × A) (r : ℕ) := view (m b.1) 0 0 (e+r)
  have hmono (b r) : Reads (h b (r+1)) (h b r) := view_mono _ _ _ (Nat.le_succ _)
  obtain ⟨r,hr,hen⟩ := K _ univ (fun b t => energy p (X b) (h b t)) card_univ.le
    (energy_bounds p X h _ hp hp1 (fun _ _ => atom_bounds _ _))
    (fun b _ => monotone_nat_of_le_succ (energy_mono p X h hp hmono b))
  let t := e+r+q (e+r)
  have hn' : e + next r = t + (D t + 1) * n t := by simp only [next,length,t,Nat.add_assoc]
  have hl : t + (D t + 1) * n t ≤ e+N := hn' ▸ Nat.add_le_add_left hr e
  have hle : t ≤ e+N := (Nat.le_add_right _ _).trans hl
  refine ⟨e+r,Nat.le_add_right _ _,hle,?_⟩
  intro j C _ u v hu hv
  obtain ⟨i,f,l,hi,hf,hgrid⟩ := H t R t (hl.trans hR) Ω Y p (m j) (φ j) hp hp1 (hs j)
  have hrow := prefix_row (m j) f i hi t
  have hcol := prefix_col (m j) f i hi t
  have hg := hgrid C u v (fun x y he => hu x y (hrow x y he))
    (fun x y he => hv x y (hcol x y he))
  have hco := coarse_view (m j) f i hi t l
  have hfi := fine_view (m j) f i hi t l (Nat.le_add_right _ _) hf
  have hck : Reads (view (restrictGrid (m j) f t) i i l) (view (m j) 0 0 (e+r)) :=
    fun x y he => view_mono _ _ _ (Nat.le_add_right _ (q (e+r))) x y (hco x y he)
  refine (coarsen_tv p (φ j ∘ edge (m j) 0 0) _ _ _ (fun z => (u z,v z))
    δ (ε/2) hp hp1 hck hfi ?_ hg).trans ht
  intro a
  have ha := hen (j,a) (mem_univ _)
  unfold h at ha
  rw [hn'] at ha
  exact ha

theorem adaptive_tv (J A : Type) [Fintype J] [Fintype A]
    (B : ℕ → Type) [∀ t, Fintype (B t)] (e q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (Ω Y : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : J → Marks 1 R Ω Y) (φ : J → Y → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ j, Grid.Exchangeable p (m j)) →
      ∃ d : ℕ, e ≤ d ∧ d + q ≤ N ∧ ∀ j (C : Type) [Fintype C] (u : Ω → B (d+q)) (v : Ω → C),
        Reads (rowPrefix (m j) (d+q)) u → Reads (colPrefix (m j) (d+q)) v →
        MergeUpper.tv (marginal p (fun z => (φ j (edge (m j) 0 0 z),u z,v z)))
          (fun w => marginal (fun z => p z *
            kernel p (φ j ∘ edge (m j) 0 0) (view (m j) 0 0 d) z w.1)
              (fun z => (u z,v z)) w.2) ≤ ε :=
  adaptive_span J A B e (fun _ => q) ε hε

end UniversalClique.Grid
