module

public import UniversalClique.NativeDecoderWindow
public import UniversalClique.NativeDecoderProbesBits

/-!
# Selective replacement of physical pair answers

The two windows concern the physical decoder and its mixed real/probe
bits. On a large change of the pair predictor or of either endpoint
predictor one can replace that pair answer arbitrarily. The probability
of an incorrect table in either branch increases by at most twice the
window tolerance, independently of the outside count.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore
open scoped Classical

abbrev PairIndex (n : ℕ) := Fin n × Fin n

variable {k n D R t : ℕ} {P E X H U : Type} (f : Slots n D ↪ Slots 1 R)
  (a : PhysicalTests k X)

def targetPairBit (e : PairIndex n) (z : TargetData f k t X P E) : Bool :=
  if e.1 < e.2 then selectDecoder f a e.1 e.2 z.1
    (z.2.2.2.1,z.2.2.1,z.2.1 (selectedKey f z.1 e.1),z.2.1 (selectedKey f z.1 e.2))
  else false

def targetSiteBits (d : ℕ) (i : Fin n) (z : TargetData f k t X P E) : SiteBits n d :=
  if h : d ≤ t then mixedPair f (selectDecoder f a) (Fin.castLE h) i z.1
    z.2.2.2.1 z.2.2.1 z.2.2.2.2 (z.2.1 (selectedKey f z.1 i))
  else fun _ _ => false

theorem targetPairBit_eq (e : PairIndex n) (y : Experiment k t R X P E × X) :
    targetPairBit f a e (targetData f y) =
      pairBits f (selectDecoder f a) y e.1 e.2 := rfl

theorem targetSiteBits_eq {d : ℕ} (hd : d ≤ t) (i : Fin n) (y : Experiment k t R X P E × X) :
    targetSiteBits f a d i (targetData f y) =
      siteBits f (selectDecoder f a) (Fin.castLE hd) i y := by
  rw [targetSiteBits,dite_eq_left hd]
  rfl

/-- A pair may use fresh randomness on a flag at either endpoint or
at the pair itself. The lower triangle stays constant. -/
def replacePairs (τ : ℝ) (pair : PairIndex n → ℝ) (site : Fin n → ℝ)
    (old fresh : PairBits n) : PairBits n :=
  fun i j => if i < j then
    if τ < pair (i,j) ∨ τ < site i ∨ τ < site j then fresh i j else old i j
  else false

private theorem replace_bound (s : Bool) (τ : ℝ) (pair : PairIndex n → ℝ)
    (site : Fin n → ℝ) (old fresh : PairBits n) :
    (if replacePairs τ pair site old fresh = answer s then (0 : ℝ) else 1) ≤
      (if old = answer s then 0 else 1) + (@ite ℝ (∃ e, τ < pair e) (Classical.propDecidable _) 1 0) +
        (@ite ℝ (∃ i, τ < site i) (Classical.propDecidable _) 1 0) := by
  by_cases hp : ∃ e, τ < pair e
  · rw [ite_eq_left hp]
    split_ifs <;> norm_num
  by_cases hu : ∃ i, τ < site i
  · rw [ite_eq_left hu]
    split_ifs <;> norm_num
  rw [ite_eq_right hp,ite_eq_right hu,add_zero,add_zero]
  by_cases he : old = answer s
  · have h : replacePairs τ pair site old fresh = answer s := by
      funext i j
      simp only [replacePairs,he,answer,show ¬ τ < pair (i,j) from fun h => hp ⟨_,h⟩,
        show ¬ τ < site i from fun h => hu ⟨_,h⟩,show ¬ τ < site j from fun h => hu ⟨_,h⟩,
        false_or,ite_false]
      split <;> rfl
    rw [ite_eq_left h,ite_eq_left he]
  rw [ite_eq_right he]
  split <;> norm_num

variable [Fintype X] [Fintype P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)

private theorem channel_nn {b : ℕ} (hd : b ≤ R) (hf : Placed b f) (l : ℕ) (s : Bool)
    (z : Experiment k t R X P E × X) : 0 ≤ (channel v p t hp hP hk hd f hf l).law v s z := by
  let c := channel v p t hp hP hk hd f hf l
  exact sum_nonneg fun j _ => mul_nonneg (c.nn j) (sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (by norm_num) (weights_nn _ _)) (c.knn j w z))

/-- The two coarse views can have different depths. Only the site output
alphabet depends on the pair depth. Each fine view can be chosen anywhere
between the corresponding coarse view and the common upper endpoint. -/
def StableDecoding (d : ℕ) (τ ε : ℝ)
    (h h' : PairIndex n → TargetData f k t X P E → H)
    (u u' : Fin n → TargetData f k t X P E → U) : Prop :=
  let ρ := targetProduct f v p t P E
  ∀ (L M : Type) (l : PairIndex n → TargetData f k t X P E → L)
    (m : Fin n → TargetData f k t X P E → M)
    (g : PairIndex n → H → Bool → ℝ) (r : PairIndex n → L → Bool → ℝ)
    (w : Fin n → U → SiteBits n d → ℝ) (q : Fin n → M → SiteBits n d → ℝ),
    (∀ e, Reads (l e) (h e)) → (∀ e, Reads (h' e) (l e)) →
    (∀ i, Reads (m i) (u i)) → (∀ i, Reads (u' i) (m i)) →
    (∀ e, Version ρ (targetPairBit f a e) (h e) (g e)) →
    (∀ e, Version ρ (targetPairBit f a e) (l e) (r e)) →
    (∀ i, Version ρ (targetSiteBits f a d i) (u i) (w i)) →
    (∀ i, Version ρ (targetSiteBits f a d i) (m i) (q i)) →
    ∀ {b : ℕ} (hd : b ≤ R) (hf : Placed b f) (j : ℕ) (s : Bool)
      (fresh : Experiment k t R X P E × X → PairBits n),
    (∑ y, (channel v p t hp hP hk hd f hf j).law v s y *
      (if replacePairs τ (fun e => drift h l g r e (targetData f y))
        (fun i => drift u m w q i (targetData f y))
        (pairBits f (selectDecoder f a) y) (fresh y) = answer s then 0 else 1)) ≤ ε

theorem physical_decoder_window (n : ℕ) (hn : 2 ≤ n)
    (C τ ε : ℝ) (hc : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε)
    (next : ℕ → ℕ) (hnx : ∀ i, i < next i) :
    ∃ N : ℕ, 0 < N ∧ ∀ {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
      {δ : ℝ}, v.setup.Within C → v.Accurate δ → ∃ a : PhysicalTests k X,
      ∀ {D R t : ℕ} {P E H U : Type} [Fintype P] [Fintype E]
        (f : Slots n D ↪ Slots 1 R) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
        (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k),
      N ≤ t → ∀ (h : PairIndex n → ℕ → TargetData f k t X P E → H)
        (u : Fin n → ℕ → TargetData f k t X P E → U),
      (∀ e d, Reads (h e (d+1)) (h e d)) → (∀ i d, Reads (u i (d+1)) (u i d)) →
      ∃ d j : ℕ, d ≤ j ∧ next j ≤ N ∧ d ≤ t ∧
        StableDecoding f a v p hp hP hk d τ (2 * δ + 2 * ε)
          (fun e => h e d) (fun e => h e (next j)) (fun i => u i j) (fun i => u i (next j)) := by
  obtain ⟨N,hN,W⟩ := channel_decoder_window n hn (PairIndex n) (Fin n) Bool (SiteBits n)
    C τ ε hc hτ hε next hnx
  refine ⟨N,hN,?_⟩
  intro k X _ v δ hw ha
  obtain ⟨a,he⟩ := channel_pair_bits v ha
  refine ⟨a,?_⟩
  intro D R t P E H U _ _ f p hp hP hk ht h u hh hu
  obtain ⟨d,j,hd,hj,hpair,hsite⟩ := W f v p hp hP hk hw ha (targetPairBit f a)
    (targetSiteBits f a) h u hh hu
  refine ⟨d,j,hd,hj,hd.trans ((hnx j).le.trans (hj.trans ht)),?_⟩
  intro L M l m g r w q hl hl' hm hm' hg hr hw' hq b hb hf c s fresh
  have h₁ := hpair L l g r hl hl' hg hr hb hf c s
  have h₂ := hsite M m w q hm hm' hw' hq hb hf c s
  have h₀ := he (t := t) p hp hP hk hb f hf c hn s
  have hsum := add_le_add (add_le_add h₀ h₁) h₂
  rw [← sum_add_distrib,← sum_add_distrib,add_assoc,← two_mul] at hsum
  refine le_trans (sum_le_sum fun y _ => ?_) hsum
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_
    (channel_nn f v p hp hP hk hb hf c s y)
  simpa only [driftTest] using replace_bound s τ
    (fun e => drift (fun i => h i d) l g r e (targetData f y))
    (fun i => drift (fun i => u i j) m w q i (targetData f y))
    (pairBits f (selectDecoder f a) y) (fresh y)

end UniversalClique.Native
