module

public import UniversalClique.DecoderDrift
public import UniversalClique.NativeTargetCost
public import UniversalClique.NestedAtomsJump
public import UniversalClique.ScoreParameters

/-!
# Decoder prediction windows in both actual branches

Pick the budget before the reservoir, native alphabets and probe count.
Allow the second output family (site histories) to depend on the first
depth. The product predictors can be completed arbitrarily on null
fibres. Measure the probability of any large change in a family on the
actual channel, for every intermediate refinement and outside depth.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore FiniteSetup
open scoped Classical

theorem drift_budget (J A : Type) [Fintype J] [Fintype A]
    (M τ ε : ℝ) (hM : 0 ≤ M) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Ω H L U : Type) [Fintype Ω] (p : Ω → ℝ)
      (test : (Ω → ℝ) → ℝ) (x : J → Ω → A) (h : J → Ω → H) (u : J → Ω → U)
      (l : J → Ω → L) (g : J → H → A → ℝ) (r : J → L → A → ℝ),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      (∀ K : ℝ, 1 < K → ∀ F, (∀ z, 0 ≤ F z ∧ F z ≤ 1) →
        test F ≤ 2 * ((M + 1) / Real.log K + K * ∑ z, p z * F z)) →
      (∀ i a, Real.sqrt (energy p (atom (x i) a) (u i) -
        energy p (atom (x i) a) (h i)) ≤ η) →
      (∀ i, Reads (l i) (h i)) → (∀ i, Reads (u i) (l i)) →
      (∀ i, Version p (x i) (h i) (g i)) → (∀ i, Version p (x i) (l i) (r i)) →
      test (driftTest h l g r τ) ≤ ε := by
  obtain ⟨K,δ,hK,hδ,hb⟩ := choose_threshold M (ε/2) hM (half_pos hε)
  let c := (Fintype.card (J × A) : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  let η := τ * Real.sqrt δ / (c+1)
  have hη : 0 < η := by unfold η; positivity
  have hm : c * η ≤ τ * Real.sqrt δ := by
    refine (mul_le_mul_of_nonneg_right (show c ≤ c+1 by linarith) hη.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : c+1 ≠ 0)
  refine ⟨η,hη,?_⟩
  intro Ω H L U _ p test x h u l g r hp hp1 ht hen hl hu hg hr
  have hmean := driftTest_mean p h l g r τ x u hp hp1 hg hr hl hu hen
  have hsmall := le_of_mul_le_mul_left (hmean.trans hm) hτ
  refine (ht K hK _ (driftTest_bounds h l g r τ)).trans ?_
  have h := (add_le_add_right (mul_le_mul_of_nonneg_left hsmall (zero_lt_one.trans hK).le)
    ((M+1) / Real.log K)).trans hb
  linarith only [h]

variable {k n D R t : ℕ} {P E X : Type} [Fintype P] [Fintype E] [Fintype X]
  (f : Slots n D ↪ Slots 1 R)
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)

/-- Uniformity over the actual channel depths, intermediate inputs and
stochastic completions. The exceptional event is a union over indices. -/
def DriftBound {J A H U : Type} [Fintype A]
    (x : J → TargetData f k t X P E → A) (h : J → TargetData f k t X P E → H)
    (u : J → TargetData f k t X P E → U)
    (τ ε : ℝ) : Prop :=
  let ρ := targetProduct f v p t P E
  ∀ (L : Type) (l : J → TargetData f k t X P E → L)
    (g : J → H → A → ℝ) (r : J → L → A → ℝ),
    (∀ i, Reads (l i) (h i)) → (∀ i, Reads (u i) (l i)) →
    (∀ i, Version ρ (x i) (h i) (g i)) → (∀ i, Version ρ (x i) (l i) (r i)) →
    ∀ {b : ℕ} (hd : b ≤ R) (hf : Placed b f) (a : ℕ) (s : Bool),
    (∑ y, (channel v p t hp hP hk hd f hf a).law v s y *
      driftTest h l g r τ (targetData f y)) ≤ ε

theorem channel_decoder_window (n : ℕ) (hn : 2 ≤ n)
    (J V A : Type) [Fintype J] [Fintype V] [Fintype A] [Nonempty A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] [∀ d, Nonempty (B d)]
    (C τ ε : ℝ) (hc : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε)
    (next : ℕ → ℕ) (hnx : ∀ i, i < next i) :
    ∃ N : ℕ, 0 < N ∧ ∀ {k D R t : ℕ} {P E X H U : Type}
      [Fintype P] [Fintype E] [Fintype X] (f : Slots n D ↪ Slots 1 R)
      (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
      (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
      {δ : ℝ}, v.setup.Within C → v.Accurate δ →
      ∀ (x : J → TargetData f k t X P E → A)
        (y : ∀ d, V → TargetData f k t X P E → B d)
        (h : J → ℕ → TargetData f k t X P E → H)
        (u : V → ℕ → TargetData f k t X P E → U),
      (∀ i d, Reads (h i (d+1)) (h i d)) → (∀ i d, Reads (u i (d+1)) (u i d)) →
      ∃ d j : ℕ, d ≤ j ∧ next j ≤ N ∧
        DriftBound f v p hp hP hk x (fun i => h i d) (fun i => h i (next j)) τ ε ∧
        DriftBound f v p hp hP hk (y d) (fun i => u i j) (fun i => u i (next j)) τ ε := by
  have hm : 0 ≤ targetCost C n :=
    add_nonneg (by positivity) (mul_nonneg BoundedArity.log_two_pos.le (by positivity))
  obtain ⟨η,hη,F⟩ := drift_budget J A _ τ ε hm hτ hε
  choose ξ hξ G using fun d => drift_budget V (B d) _ τ ε hm hτ hε
  obtain ⟨N,hN,W⟩ := nested_atoms_jump J V A B η hη ξ hξ next hnx
  refine ⟨N,hN,?_⟩
  intro k D R t P E X H U _ _ _ f v p hp hP hk δ hw ha x y h u hh hu
  let ρ := targetProduct f v p t P E
  have hρ : ∀ z, 0 ≤ ρ z := targetProduct_nn f v p t hp
  have hρ1 : ∑ z, ρ z = 1 := targetProduct_sum f v p t hp hP hk
  obtain ⟨d,j,hd,hj,hx,hy⟩ := W _ H U ρ x y h u hρ hρ1 hh hu
  refine ⟨d,j,hd,hj,?_,?_⟩
  · intro L l g r hl hn' hg hr b hb hf a s
    let test := fun F : TargetData f k t X P E → ℝ => ∑ z, (channel v p t hp hP hk hb f hf a).law v s z *
      F (targetData f z)
    exact F _ _ _ _ ρ test x _ _ l g r hρ hρ1
      (fun _ hK => channel_target_cost f v p t hp hP hk hb hf a hc hw ha hn hK s)
      hx hl hn' hg hr
  intro L l g r hl hn' hg hr b hb hf a s
  let test := fun F : TargetData f k t X P E → ℝ => ∑ z, (channel v p t hp hP hk hb f hf a).law v s z *
    F (targetData f z)
  exact G d _ _ _ _ ρ test (y d) _ _ l g r hρ hρ1
    (fun _ hK => channel_target_cost f v p t hp hP hk hb hf a hc hw ha hn hK s)
    hy hl hn' hg hr

end UniversalClique.Native
