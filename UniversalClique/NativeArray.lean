module

public import UniversalClique.NativePrediction
public import UniversalClique.NativeDisclosureArray

/-!
# Approximation by exact arrays from native pair observations

All four projections and all pairs use a single set of sampled roles.
The first prefix fixes the vertex features. Additional past rows supply
public information for vertex independence without enlarging the features.
The sizes are uniform in the hidden space and its probability distribution.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair ArrayModel Finset
open scoped Classical

/-- The model keeps the true public marginal. The comparison kernels have
exactly the required two arm marginals, also at unused vertex pairs. -/
def Models {Ω H V F A L B : Type} [Fintype Ω] [Fintype H] [Fintype V] [Fintype F]
    [Fintype A] [Fintype L] [Fintype B] {n : ℕ} (p : Ω → ℝ) (h : Ω → H)
    (v : Ω → Fin n → V) (g : V → F) (y : Ω → Pair n → Mark A L) (pub : A → B)
    (dummy : A) (δ : ℝ) : Prop :=
  ∃ k : Announced n H F B → Kernels n V A L, (∀ t, (k t).dummy = dummy) ∧
    err p (fun z => (k (announced h v g y pub z)).draw (v z) (y z))
      (announced h v g y pub) (fun t => (k t).law) ≤ δ

variable {n R : ℕ} {W P S : Type} [Fintype W] [Fintype P] [DecidableEq P]
    [Fintype S] [Inhabited S]

/-- The initial prefix may be required to have any prescribed minimum size.
The output includes a single placement of the targets and extra rows, a
history length, and complete no-signalling laws at all public values. -/
def Sampled (n e : ℕ) (p : W → ℝ) (m : Data W P S) (R : ℕ) (δ : ℝ) : Prop :=
  ∃ (d D : ℕ) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ),
    e ≤ d ∧ d + (D+1)*n ≤ R ∧ Placed d f ∧ l < D ∧
    Models (uniform 1 R P p) (history m hd f l) (vertices m hd f)
      (fun a => a false) (edges m f) Prod.fst default δ

/-- The occupied prefix has a uniform bound even if the reservoir
is much larger than the minimum required by the search. -/
theorem sampled_array_bounded (n e : ℕ) (S : Type) [Fintype S] [Inhabited S]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (P W : Type) [Fintype P] [DecidableEq P] [Fintype W]
      (p : W → ℝ) (m : Data W P S), 2 * (R+1) ≤ Fintype.card P →
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      ∃ (d D : ℕ) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ),
        e ≤ d ∧ d + (D+1)*n ≤ N ∧ Placed d f ∧ l < D ∧
        Models (uniform 1 R P p) (history m hd f l) (vertices m hd f)
          (fun a => a false) (edges m f) Prod.fst default δ := by
  let ε := δ / (2 + 12 * (n : ℝ)^2)
  have hε : 0 < ε := by unfold ε; positivity
  let _ : ∀ d, Fintype (Vertex d S) := fun _ => inferInstance
  let _ : ∀ d, Nonempty (Vertex d S) := fun _ => inferInstance
  obtain ⟨D,N,hN,_,H⟩ := joint_window Mode (Panel S) (Block S) n
    (fun d => Vertex d S) e ε ε hε hε
  refine ⟨N,hN,?_⟩
  intro R hR P W _ _ _ p m hP hp hp1
  obtain ⟨d,hd,hs,he,hv⟩ := H R hR P W p (panel m) (fun _ => output) hP hp hp1
  have ht := hs.trans hR
  have hd' : d ≤ R := (Nat.le_add_right _ _).trans ht
  obtain ⟨f,hf⟩ := placement ht
  obtain ⟨l,k,hl,hk,hk1,hv'⟩ :=
    hv (Base d) (Display d S) f (base hd') (b m) Prod.snd (hf.disjoint hd')
  refine ⟨d,D d,hd',f,l,hd,hs,hf,hl,?_⟩
  have hu : (∑ z, uniform 1 R P p z) = 1 := uniform_sum _ hp1 (by simpa using hP)
  have hv₀ : err (uniform 1 R P p) (vertices m hd' f) (history m hd' f l)
      (fun t a => ∏ i, k t i (a i)) ≤ ε := by
    have hh : (fun z i => vertex (subMarks f (base hd') (b m)) Prod.snd i z) =
        vertices m hd' f := funext fun z => funext fun i => vertices_eq m hd' f i z
    rw [hh] at hv'
    exact hv'
  have hc : 2 * ε + 12 * (n : ℝ)^2 * ε = δ := by
    rw [← add_mul]
    exact mul_div_cancel₀ _ (by positivity)
  rw [← hc]
  refine disclose_array _ (history m hd' f l) (vertices m hd' f) (fun a => a false)
    (edges m f) Prod.fst default k ε ε (uniform_nn _ hp) hu hε.le hk hk1 hv₀ ?_ ?_
    (four_predictions m hd' f l hp hf he)
  · intro i hi z
    rw [edges,ite_eq_left hi]
    rfl
  intro i hi
  exact ⟨default,fun z => ite_eq_right hi⟩

theorem sampled_array (n e : ℕ) (S : Type) [Fintype S] [Inhabited S]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (P W : Type) [Fintype P] [DecidableEq P] [Fintype W]
      (p : W → ℝ) (m : Data W P S), 2 * (R+1) ≤ Fintype.card P →
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Sampled n e p m R δ := by
  obtain ⟨N,hN,H⟩ := sampled_array_bounded n e S δ hδ
  refine ⟨N,hN,?_⟩
  intro R hR P W _ _ _ p m hP hp hp1
  obtain ⟨d,D,hd,f,l,he,hs,hf,hl,h⟩ := H R hR P W p m hP hp hp1
  exact ⟨d,D,hd,f,l,he,hs.trans hR,hf,hl,h⟩

end UniversalClique.Native
