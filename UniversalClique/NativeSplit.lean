module

public import UniversalClique.NativeChannel

/-!
# The native array estimate in the common split comparison

The outside set is determined by the two prefixes chosen by the array
proof. There is no further choice of a law or a sampling depth when
returning to the comparison with the message. The estimate concerns the
native marginal, before disclosing any decoder observations.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid RelativeEntropy

set_option synthInstance.maxSize 4096 in
theorem split_array (n e t : ℕ) (E Z : Type) [Fintype E] [Fintype Z] [Inhabited Z]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ R ≥ N, ∀ (P : Type) [Fintype P] [DecidableEq P]
      (hP : 2 * (R+1) ≤ Fintype.card P) (k : ℕ) (hk : Fintype.card P + Fintype.card E ≤ k)
      (X : Type) [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
      (hp : v.Marginals p) (r : ℝ → Z),
      ∃ (d D : ℕ) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (hf : Placed d f) (l : ℕ),
        let a := channel v p t hp hP hk hd f hf l
        let m := keyMarks v p t r P E
        e ≤ d ∧ d + (D+1)*n ≤ R ∧ l < D ∧
        Models (marginal (a.refLaw v) Prod.fst) (history m hd f l) (vertices m hd f)
          (fun x => x false) (edges m f) Prod.fst default δ ∧
        ∀ γ, v.Accurate γ → ∀ s, marginal (a.law v s) Prod.fst =
          marginal (a.refLaw v) Prod.fst := by
  obtain ⟨N,hN,H⟩ := key_array n e t E Z δ hδ
  refine ⟨N,hN,?_⟩
  intro R hR P _ _ hP k hk X _ v p hp r
  obtain ⟨d,D,hd,f,l,he,hs,hf,hl,h⟩ := H R hR P hP k hk X v p hp r
  refine ⟨d,D,hd,f,hf,l,he,hs,hl,?_,?_⟩
  · rw [channel_ref]
    exact h
  intro γ ha s
  rw [channel_ref,channel_actual _ _ _ _ _ _ _ _ _ _ ha]

end UniversalClique.Native
