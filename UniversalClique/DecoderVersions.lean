module

public import UniversalClique.LocalProducts
public import UniversalClique.DecoderDrift

/-!
# Identifying the decoder kernels under a separate reference law

Both stages of the joint approximation use versions of the conditional
probabilities from the reference experiment. In particular, a recoded
input must determine exactly the same fibres on that experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy MergeUpper
open scoped Classical

variable {I J Ω H A B L M U V : Type} [Fintype Ω]

theorem kernel_of_same_views (ρ : Ω → ℝ) (x : Ω → A) (s : Ω → U) (t : Ω → V)
    (hs : Reads s t) (ht : Reads t s) (z : Ω) :
    kernel ρ x s z = kernel ρ x t z := by
  have eq (w) : s w = s z ↔ t w = t z := ⟨hs w z,ht w z⟩
  funext a
  simp only [kernel,pred,Pool.mean,marginal,eq]

variable [Fintype H] [Fintype I] [Fintype J] [Fintype A] [Fintype B]

/-- The approximated law is p. Both conditional predictions, on their
actual local inputs, come from ρ. The pair kernel is normalized for
every possible tuple of generated site values. -/
def Calibrated (ρ p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (ε : ℝ) : Prop :=
  ∃ (F : I → L → B → ℝ) (G : J → M → A → ℝ),
    (∀ i, Version ρ (u i) (fun z => l i (h z)) (F i)) ∧
    (∀ j, Version ρ (v j) (fun z => r j ((fun i => u i z),h z)) (G j)) ∧
    tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (fun w => marginal p h w.2.2 * (∏ i, F i (l i w.2.2) (w.2.1 i)) *
        ∏ j, G j (r j w.2) (w.1 j)) ≤ ε

variable {ρ p : Ω → ℝ} {s : I → Ω → U} {t : J → Ω → V}
    {h : Ω → H} {u : I → Ω → B} {v : J → Ω → A} {l : I → H → L}
    {r : J → (I → B) × H → M} {ε : ℝ}

theorem Calibrated.forget (hs : Calibrated ρ p h u v l r ε) : Sequential p h u v l r ε := by
  obtain ⟨F,G,hF,hG,he⟩ := hs
  exact ⟨F,G,fun i => (hF i).nn,fun i => (hF i).norm,fun j => (hG j).nn,
    fun j => (hG j).norm,he⟩

theorem Predicted.calibrate (hs : Predicted ρ s t p h u v l r ε)
    (hl : ∀ i, Reads (s i) (fun z => l i (h z)))
    (hl' : ∀ i, Reads (fun z => l i (h z)) (s i))
    (hr : ∀ j, Reads (t j) (fun z => r j ((fun i => u i z),h z)))
    (hr' : ∀ j, Reads (fun z => r j ((fun i => u i z),h z)) (t j)) :
    Calibrated ρ p h u v l r ε := by
  obtain ⟨F,G,hF,hF1,hG,hG1,hu,hv,he⟩ := hs
  exact ⟨F,G,fun i => ⟨fun z hz => (hu i z hz).trans
    (kernel_of_same_views _ _ _ _ (hl i) (hl' i) z),hF i,hF1 i⟩,
    fun j => ⟨fun z hz => (hv j z hz).trans
    (kernel_of_same_views _ _ _ _ (hr j) (hr' j) z),hG j,hG1 j⟩,he⟩

end UniversalClique.FiniteScore
