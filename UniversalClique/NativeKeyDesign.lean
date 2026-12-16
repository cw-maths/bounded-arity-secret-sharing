module

public import UniversalClique.NativeKeyView

/-!
# Predicting a likelihood from finite endpoint marks

The mean error is under the tagged product reference. The identity
expressing the predictor as a function of the marks is pointwise, so
it also applies to actual-key draws. No error estimate under the
actual-key law is asserted.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset FiniteScore Native RelativeEntropy
open scoped Classical

/-- The mark alphabet and rounding map are fixed before the number of
physical keys and their law. The same predictor works for any choice
of copies, with a readout tailored to that choice. -/
theorem design_for_key_tables (s : ℕ) (hs : 3 ≤ s) (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L), s ≤ n ∧ 0 < d ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ U : Finset (Fin n), U.card = s →
        ∃ f : Sample n d k × (X × (Fin k → X)) → ℝ,
          (∑ z, tagged (v.reference p) z * |v.likelihood n d p (native d U) z - f z|) ≤ ε ∧
          ∀ (t : ℕ) (g : Fin n → Option (Fin t)) (a : Fin n → Bool),
            (∀ i ∈ U, g i = none → a i = true) →
            ∃ F : (↥U → ↥U → KeyMark (Fin d × Fin n) t ↥L) → ℝ,
              ∀ (e : Sample n d k) (w : KeyDraw k t X),
                F (fun x y => v.keyTable p t e r w x y (a x) (a y)) =
                  f (e,selectCopies e w g) := by
  obtain ⟨n,d,L,q,hn,hd,hq,H⟩ := design_for_keys s hs C ε hc hε
  let r (x : ℝ) : ↥L := ⟨q (max x 0),hq _ (le_max_right _ _)⟩
  refine ⟨n,d,L,r,hn,hd,?_⟩
  intro k hk X _ v hw p hp U hU
  obtain ⟨f,hf,he⟩ := H k hk X v hw p hp U hU
  refine ⟨f,he,?_⟩
  intro t g a ha
  have hU' : U.Nonempty := card_pos.mp (by omega)
  let tab (z : Sample n d k × KeyDraw k t X) (x y : ↥U) :=
    v.keyTable p t z.1 r z.2 x y (a x) (a y)
  let pred' (z : Sample n d k × KeyDraw k t X) := f (z.1,selectCopies z.1 z.2 g)
  have hh : rounded (Subtype.val ∘ r) (v.likelihood n d p) = rounded q (v.likelihood n d p) := by
    funext A z
    have hnn : 0 ≤ v.likelihood n d p A z := by
      rw [show z = (z.1,z.2) from rfl,v.likelihood_ratio]
      exact div_nonneg (marginal_nonneg (weights_nn _) _ _)
        (marginal_nonneg (fun _ => mul_nonneg (weights_nn _ _)
          (prod_nonneg fun _ _ => hp.nonneg _ _ _)) _ _)
    simp only [rounded,Function.comp_apply,r,max_eq_left hnn]
  have hread : Reads tab pred' := by
    intro z z' hz
    apply hf
    rw [← hh]
    exact v.keyTable_view p r Subtype.val U hU' g a ha _ _ _ _
      (fun x hx y hy => congrFun (congrFun hz ⟨x,hx⟩) ⟨y,hy⟩)
  refine ⟨fun u => if h : ∃ z, tab z = u then pred' h.choose else 0,?_⟩
  intro e w
  have h : ∃ z, tab z = tab (e,w) := ⟨_,rfl⟩
  exact (dite_eq_left h).trans (hread _ _ h.choose_spec)

end UniversalClique
