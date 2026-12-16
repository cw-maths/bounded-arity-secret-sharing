module

public import UniversalClique.NativeSplit
public import UniversalClique.SplitPredictor

/-!
# Native arrays with a bounded table of probes at each synthetic address

The physical reservoir may contain many more keys and rows than are
queried. A single entry records all choices of one positive row per
synthetic address, a subset to observe and two endpoint queries.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset FiniteScore RelativeEntropy
open scoped Classical

abbrev MultiMark (B : Type) (u : ℕ) (Z : Type) :=
  (B → Fin (u+1)) → KeyMark B u Z

variable {B P E X Z : Type} {k t u : ℕ} (ι : B ↪ E)
    (e : AssignmentKeys P E k) (hu : u ≤ t)

def subKeys : AssignmentKeys P B k := ((Function.Embedding.refl P).sumMap ι).trans e

/-- Row zero of the shorter table selects a separate probe at each
synthetic address. Ordinary positive rows are simply truncated. -/
def probeDraw (w : KeyDraw k t X) (γ : B → Fin (u+1)) : KeyDraw k u X :=
  (w.1,Fin.cases (fun i =>
    if h : ∃ b, e (.inr (ι b)) = i then w.2 (Fin.castLE (Nat.succ_le_succ hu) (γ h.choose)) i
    else w.2 0 i) (fun j => w.2 (Fin.castLE hu j).succ))

theorem probeDraw_synthetic (w : KeyDraw k t X) (γ : B → Fin (u+1)) (b : B) :
    (probeDraw ι e hu w γ).2 0 (e (.inr (ι b))) =
      w.2 (Fin.castLE (Nat.succ_le_succ hu) (γ b)) (e (.inr (ι b))) := by
  have h : ∃ a, e (.inr (ι a)) = e (.inr (ι b)) := ⟨b,rfl⟩
  have he : h.choose = b := ι.injective (Sum.inr.inj (e.injective h.choose_spec))
  simp only [probeDraw,Fin.cases_zero,dite_eq_left h,he]

theorem probeDraw_positive (w : KeyDraw k t X) (γ : B → Fin (u+1)) (j : Fin u) :
    (probeDraw ι e hu w γ).2 j.succ = w.2 (Fin.castLE hu j).succ := by
  simp only [probeDraw,Fin.cases_succ]

variable [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)

def multiTable : Data (KeyDraw k t X) P (MultiMark B u Z) :=
  fun w x y a b γ =>
    v.keyTable p u (subKeys ι e) r (probeDraw ι e hu w γ) x y a b

theorem multiTable_local (w w' : KeyDraw k t X) (x y : P) (a b : Bool)
    (hz : w.1.1 = w'.1.1) (hp : w.2 = w'.2)
    (hx : a = true → w.1.2 (e (.inl x)) = w'.1.2 (e (.inl x)))
    (hy : b = true → w.1.2 (e (.inl y)) = w'.1.2 (e (.inl y))) :
    multiTable ι e hu v p r w x y a b = multiTable ι e hu v p r w' x y a b := by
  funext γ
  exact v.keyTable_local p u (subKeys ι e) r _ _ _ _ _ _ hz
    (by simp only [probeDraw,hp]) hx hy

/-- Read a table entry as a native split mark at any visible support
whose physical coordinates are the requested columns. -/
theorem multiTable_split {n d : ℕ} (s : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (w : KeyDraw k t X) (x y : P) (a b : Bool) (γ : B → Fin (u+1))
    (A : Finset B) (i j : Choice u) (S : Finset (Role n d)) (hv : Visible U d S)
    (hs : S.map s = columns (subKeys ι e) x y A (allowed a i)
      (if x = y then none else allowed b j)) (m : X) :
    let z := copies (probeDraw ι e hu w γ) (subKeys ι e) x y (allowed a i)
      (if x = y then none else allowed b j)
    v.splitMark p s U r (z.1,m) (observe (S.map s) z).2 =
      some (multiTable ι e hu v p r w x y a b γ A i j) := by
  intro z
  rw [v.splitMark_observe p s U r S hv z m,v.likelihood_ratio,hs]
  rfl

def multiMarks (P : Type) :
    Data (AssignmentKeys P E k × KeyDraw k t X) P (MultiMark B u Z) :=
  fun w => multiTable ι w.1 hu v p r w.2

set_option synthInstance.maxSize 4096 in
/-- Choose the size threshold before the full probe count, the embedding
of synthetic addresses, the setup and the rounding map. -/
theorem multi_split_array (n e₀ u : ℕ) (B Z : Type) [Fintype B] [Fintype Z] [Inhabited Z]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e₀ < N ∧ ∀ R ≥ N, ∀ (P E : Type) [Fintype P] [Fintype E] [DecidableEq P]
      (hP : 2 * (R+1) ≤ Fintype.card P) (k : ℕ) (hk : Fintype.card P + Fintype.card E ≤ k)
      (X : Type) [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
      (hp : v.Marginals p) (r : ℝ → Z) (ι : B ↪ E) (t : ℕ) (hu : u ≤ t),
      ∃ (d D : ℕ) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (hf : Placed d f) (l : ℕ),
        let a := channel v p t hp hP hk hd f hf l
        let m := multiMarks ι hu v p r P
        e₀ ≤ d ∧ d + (D+1)*n ≤ N ∧ 2*d + l*n ≤ 2*N ∧ l < D ∧
        Models (marginal (a.refLaw v) Prod.fst) (history m hd f l) (vertices m hd f)
          (fun x => x false) (edges m f) Prod.fst default δ ∧
        ∀ γ, v.Accurate γ → ∀ s, marginal (a.law v s) Prod.fst =
          marginal (a.refLaw v) Prod.fst := by
  obtain ⟨N,hN,H⟩ := sampled_array_bounded n e₀ (MultiMark B u Z) δ hδ
  refine ⟨N,hN,?_⟩
  intro R hR P E _ _ _ hP k hk X _ v p hp r ι t hu
  have hn : Nonempty (AssignmentKeys P E k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  obtain ⟨d,D,hd,f,l,he,hs,hf,hl,h⟩ :=
    H R hR P _ (tagged (v.probed p t)) (multiMarks ι hu v p r P) hP
      (fun z => mul_nonneg (by positivity) (v.probed_nn p t hp _))
      (tagged_sum _ (v.probed_sum p t hp))
  have hbound : 2*d + l*n ≤ 2*N := by
    have : l*n ≤ (D+1)*n := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨d,D,hd,f,hf,l,he,hs,hbound,hl,?_,?_⟩
  · rw [channel_ref]
    exact h
  intro γ ha s
  rw [channel_ref,channel_actual _ _ _ _ _ _ _ _ _ _ ha]

end UniversalClique.Native
