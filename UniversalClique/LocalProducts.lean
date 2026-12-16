module

public import UniversalClique.KernelCompose
public import UniversalClique.AtomKernel

/-!
# Composing two layers of local probability kernels

Complete each individual kernel on its own input before composing.
Thus even a newly generated tuple of zero original probability is
handled by a product of kernels with the specified local arguments.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy
open scoped Classical

variable {I J Ω H A B L M U V : Type} [Fintype Ω] [Fintype H]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B]

def Sequential (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (ε : ℝ) : Prop :=
  ∃ (F : I → L → B → ℝ) (G : J → M → A → ℝ),
    (∀ i t b, 0 ≤ F i t b) ∧ (∀ i t, ∑ b, F i t b = 1) ∧
    (∀ j t a, 0 ≤ G j t a) ∧ (∀ j t, ∑ a, G j t a = 1) ∧
    MergeUpper.tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (fun w => marginal p h w.2.2 * (∏ i, F i (l i w.2.2) (w.2.1 i)) *
        ∏ j, G j (r j w.2) (w.1 j)) ≤ ε

theorem local_completion [Nonempty A] (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z)
    (x : Ω → A) (s : Ω → U) (y : Ω → V) (hr : Reads y s) :
    ∃ G : V → A → ℝ, (∀ z, 0 < p z → G (y z) = kernel p x s z) ∧
      (∀ a b, 0 ≤ G a b) ∧ (∀ a, ∑ b, G a b = 1) :=
  completion p y (kernel p x s)
    (fun z w he => funext fun _ => reads_pred _ _ _ z w (hr z w he))
    (fun z _ a => (kernel_bound p x s hp z a).1) (kernel_sum p x s hp)

/-- The two kernels in the TV approximation are fixed on observations
of positive reference mass, including when the compared law differs
from the reference. The conditioning views can be recoded later. -/
def Predicted (ρ : Ω → ℝ) (s : I → Ω → U) (t : J → Ω → V) (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (ε : ℝ) : Prop :=
  ∃ (F : I → L → B → ℝ) (G : J → M → A → ℝ),
    (∀ i t b, 0 ≤ F i t b) ∧ (∀ i t, ∑ b, F i t b = 1) ∧
    (∀ j t a, 0 ≤ G j t a) ∧ (∀ j t, ∑ a, G j t a = 1) ∧
    (∀ i z, 0 < ρ z → F i (l i (h z)) = kernel ρ (u i) (s i) z) ∧
    (∀ j z, 0 < ρ z → G j (r j ((fun i => u i z),h z)) = kernel ρ (v j) (t j) z) ∧
    MergeUpper.tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (fun w => marginal p h w.2.2 * (∏ i, F i (l i w.2.2) (w.2.1 i)) *
        ∏ j, G j (r j w.2) (w.1 j)) ≤ ε

theorem Predicted.forget {ρ p : Ω → ℝ} {s : I → Ω → U} {t : J → Ω → V}
    {h : Ω → H} {u : I → Ω → B} {v : J → Ω → A} {l : I → H → L}
    {r : J → (I → B) × H → M} {ε : ℝ} (hs : Predicted ρ s t p h u v l r ε) :
    Sequential p h u v l r ε := by
  obtain ⟨F,G,hF,hF1,hG,hG1,_,_,he⟩ := hs
  exact ⟨F,G,hF,hF1,hG,hG1,he⟩

theorem predicted_of_layers [Nonempty A] [Nonempty B]
    (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (s : I → Ω → U) (t : J → Ω → V)
    (ε₁ ε₂ : ℝ) (hp : ∀ z, 0 ≤ p z)
    (hl : ∀ i, Reads (fun z => l i (h z)) (s i))
    (hr : ∀ j, Reads (fun z => r j ((fun i => u i z),h z)) (t j))
    (h1 : MergeUpper.tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (fun w => marginal (fun z => p z * ∏ j, kernel p (v j) (t j) z (w.1 j))
        (fun z => ((fun i => u i z),h z)) w.2) ≤ ε₁)
    (h2 : MergeUpper.tv (marginal p (fun z => ((fun i => u i z),h z)))
      (fun w => marginal (fun z => p z * ∏ i, kernel p (u i) (s i) z (w.1 i)) h w.2) ≤ ε₂) :
    Predicted p s t p h u v l r (ε₁ + ε₂) := by
  choose F hF hF0 hF1 using fun i => local_completion p hp (u i) (s i) _ (hl i)
  choose G hG hG0 hG1 using fun j => local_completion p hp (v j) (t j) _ (hr j)
  refine ⟨F,G,hF0,hF1,hG0,hG1,hF,hG,?_⟩
  let P (z : Ω) (b : I → B) := ∏ i, kernel p (u i) (s i) z (b i)
  let Q (z : Ω) (a : J → A) := ∏ j, kernel p (v j) (t j) z (a j)
  let R (w : (I → B) × H) (a : J → A) := ∏ j, G j (r j w) (a j)
  have he (z) (hz : 0 < p z) : R ((fun i => u i z),h z) = Q z := by
    funext a
    exact prod_congr rfl fun j _ => congrFun (hG j z hz) (a j)
  have hR (w) : ∑ a, R w a = 1 := by
    unfold R
    rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun j => G j (r j w))]
    simp only [hG1,prod_const_one]
  have hc := compose_given p h (fun z i => u i z) (fun z j => v j z) P Q R ε₁ ε₂ hp
    he (fun _ _ => prod_nonneg fun _ _ => hG0 _ _ _) hR h1 h2
  refine le_trans (le_of_eq ?_) hc
  congr 1
  funext w
  apply congrArg (· * R w.2 w.1)
  rw [marginal,marginal,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : h z = w.2.2
  · rw [ite_eq_left hx,ite_eq_left hx,← hx]
    rcases (hp z).eq_or_lt with hz|hz
    · simp [← hz]
    exact congrArg (p z * ·) (prod_congr rfl fun i _ => congrFun (hF i z hz) _)
  simp only [ite_eq_right hx,zero_mul]
theorem sequential_of_layers [Nonempty A] [Nonempty B]
    (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (s : I → Ω → U) (t : J → Ω → V)
    (ε₁ ε₂ : ℝ) (hp : ∀ z, 0 ≤ p z)
    (hl : ∀ i, Reads (fun z => l i (h z)) (s i))
    (hr : ∀ j, Reads (fun z => r j ((fun i => u i z),h z)) (t j))
    (h1 : MergeUpper.tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (fun w => marginal (fun z => p z * ∏ j, kernel p (v j) (t j) z (w.1 j))
        (fun z => ((fun i => u i z),h z)) w.2) ≤ ε₁)
    (h2 : MergeUpper.tv (marginal p (fun z => ((fun i => u i z),h z)))
      (fun w => marginal (fun z => p z * ∏ i, kernel p (u i) (s i) z (w.1 i)) h w.2) ≤ ε₂) :
    Sequential p h u v l r (ε₁ + ε₂) := by
  exact (predicted_of_layers p h u v l r s t ε₁ ε₂ hp hl hr h1 h2).forget

end UniversalClique.FiniteScore
