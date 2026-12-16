module

public import UniversalClique.PosteriorCoarse
public import UniversalClique.LocalProducts
public import UniversalClique.RevealMark

/-!
# Composing the two estimates in (7)

First sample the native observations. Draw the public decoder probes
from their law given the public part alone, then use the local site and
pair kernels. Replacing the public-probe law costs its joint error once.
-/

@[expose] public section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω G X H I J A B L M : Type} [Fintype Ω] [Fintype G] [Fintype X]
  [Fintype H] [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem joint_approximation (p : Ω → ℝ) (g : Ω → G) (x : Ω → X) (h : Ω → H)
    (u : I → Ω → B) (v : J → Ω → A) (l : I → G × X → L)
    (r : J → (I → B) × G × X → M) (ε δ : ℝ)
    (hs : Sequential p (fun z => (g z,x z)) u v l r ε)
    (ht : posteriorGap p g x h ≤ δ) :
    ∃ (F : I → L → B → ℝ) (K : J → M → A → ℝ),
      (∀ i t b, 0 ≤ F i t b) ∧ (∀ i t, ∑ b, F i t b = 1) ∧
      (∀ j t a, 0 ≤ K j t a) ∧ (∀ j t, ∑ a, K j t a = 1) ∧
      tv (marginal p (fun z => ((fun j => v j z),(fun i => u i z),g z,x z)))
        (fun w => marginal (fun z => p z * kernel p g h z w.2.2.1) x w.2.2.2 *
          (∏ i, F i (l i w.2.2) (w.2.1 i)) * ∏ j, K j (r j w.2) (w.1 j)) ≤ ε + δ := by
  obtain ⟨F,K,hF,hF1,hK,hK1,he⟩ := hs
  refine ⟨F,K,hF,hF1,hK,hK1,(ArmRepair.triangle _ _ _).trans (add_le_add he ?_)⟩
  let f (t : G × X) (b : I → B) := ∏ i, F i (l i t) (b i)
  let k (t : (I → B) × G × X) (a : J → A) := ∏ j, K j (r j t) (a j)
  have hf (t) : ∑ b, f t b = 1 := by
    unfold f
    rw [← Fintype.prod_sum (κ := fun _ : I => B) (fun i => F i (l i t))]
    simp only [hF1,prod_const_one]
  have hk (t) : ∑ a, k t a = 1 := by
    unfold k
    rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun j => K j (r j t))]
    simp only [hK1,prod_const_one]
  let b₀ := marginal p (fun z => (g z,x z))
  let b₁ (w : G × X) := marginal (fun z => p z * kernel p g h z w.1) x w.2
  let model (b : G × X → ℝ) := ArmRepair.attach (ArmRepair.attach b f) k
  change tv (model b₀) (model b₁) ≤ δ
  unfold model
  rw [ArmRepair.attach_change _ _ k (fun _ _ => prod_nonneg fun _ _ => hK _ _ _) hk,
    ArmRepair.attach_change _ _ f (fun _ _ => prod_nonneg fun _ _ => hF _ _ _) hf]
  exact forget_tv p g h (fun z => (x z,h z)) x (fun _ _ hz => (Prod.mk.inj hz).1) δ ht

end UniversalClique.FiniteScore
