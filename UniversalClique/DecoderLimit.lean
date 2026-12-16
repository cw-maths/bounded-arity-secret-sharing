module

public import UniversalClique.PublicLimit
public import UniversalClique.NativeDecoderWindow

/-!
# Decoder stability with growing observation alphabets

The product experiment is fixed within each reservoir. The chosen
observation can depend on the setup, but its size is bounded before
the budget for a later split is given. The inputs of the two predictors
need not use the same mark alphabet or even the same type of display.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore Filter
open scoped Classical

abbrev Reservoir.Target (r : Reservoir) {m D : ℕ} (f : Slots m D ↪ Slots 1 r.R) :=
  TargetData f r.k r.t r.X r.P r.E

set_option maxHeartbeats 600000 in
/-- For a fixed finite output family choose a uniformly bounded
observation. At every later fixed budget the exceptional probability
is small for all admissible refinements, both secrets and all outside
depths. A non-refinement cannot satisfy both readout premises of
`DriftBound`. -/
theorem channel_prediction_limit {ι : Type*} (U : Ultrafilter ι) {m : ℕ} (hm : 2 ≤ m)
    {J A : Type} [Fintype J] [Fintype A]
    {C τ ε : ℝ} (hc : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε)
    (r : ι → Reservoir) {D : ι → ℕ} (f : ∀ i, Slots m (D i) ↪ Slots 1 (r i).R)
    {δ : ι → ℝ} (hw : ∀ i, (r i).v.setup.Within C) (ha : ∀ i, (r i).v.Accurate (δ i))
    (x : ∀ i, J → (r i).Target (f i) → A)
    {S : ι → Type*} (size : ∀ i, S i → ℕ) (seed : ∀ i, S i)
    {N₀ : ℕ} (hs : ∀ i, size i (seed i) ≤ N₀)
    {H : ∀ i, S i → Type} (h : ∀ i s, J → (r i).Target (f i) → H i s) :
    ∃ (N : ℕ) (a : ∀ i, S i), (∀ i, size i (a i) ≤ N) ∧
      ∀ L : ℕ, ∀ᶠ i in U, ∀ s, size i s ≤ L →
        DriftBound (f i) (r i).v (r i).p (r i).hp (r i).hP (r i).hk
          (x i) (h i (a i)) (h i s) τ ε := by
  have hM : 0 ≤ FiniteSetup.targetCost C m :=
    add_nonneg (by positivity) (mul_nonneg BoundedArity.log_two_pos.le (by positivity))
  obtain ⟨η,hη,F⟩ := drift_budget J A _ τ ε hM hτ hε
  let ρ := fun i => targetProduct (f i) (r i).v (r i).p (r i).t (r i).P (r i).E
  have hp (i) : ∀ z, 0 ≤ ρ i z := targetProduct_nn _ _ _ _ (r i).hp
  have h1 (i) : ∑ z, ρ i z = 1 := targetProduct_sum _ _ _ _ (r i).hp (r i).hP (r i).hk
  let e := fun i s (y : J × A) => energy (ρ i) (atom (x i y.1) y.2) (h i s y.1)
  obtain ⟨N,a,hN,Hlim⟩ := prediction_limit U size seed hs e
    (fun i s y => atom_energy_bounds _ _ _ _ (hp i) (h1 i)) hη
  refine ⟨N,a,hN,fun L => ?_⟩
  filter_upwards [Hlim L] with i hi
  intro s hL B l g q hl hu hg hq b hd hf depth bit
  have hmono (y) : e i (a i) y ≤ e i s y := by
    have hr : Reads (h i s y.1) (h i (a i) y.1) :=
      fun z w he => hl y.1 z w (hu y.1 z w he)
    unfold e
    rw [← sub_nonneg,← step _ _ _ _ (hp i) hr]
    exact sum_nonneg fun z _ => mul_nonneg (hp i z) (sq_nonneg _)
  let v := r i
  let test := fun G : v.Target (f i) → ℝ =>
    ∑ z, (channel v.v v.p v.t v.hp v.hP v.hk hd (f i) hf depth).law v.v bit z *
      G (targetData (f i) z)
  exact F _ _ _ _ (ρ i) test (x i) (h i (a i)) (h i s) l g q (hp i) (h1 i)
    (fun _ hK => channel_target_cost (f i) v.v v.p v.t v.hp v.hP v.hk hd hf depth
      hc (hw i) (ha i) hm hK bit)
    (fun j y => hi s hL hmono (j,y)) hl hu hg hq

end UniversalClique.Native
