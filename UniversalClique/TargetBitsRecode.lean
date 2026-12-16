module

public import UniversalClique.LocalProducts
public import UniversalClique.KernelForget

/-!
# Changing the observations of a sequential model

A common display may be coarsened if each local kernel's old input
can be recovered from its new input. For the pair kernels, recovery
must hold for *all* possible site outputs, including newly generated
tuples outside the original support. No increase in TV is needed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy MergeUpper
open scoped Classical

variable {Ω H H' L L' M M' I J A B : Type}

private theorem recover_input [Nonempty L] (g : Ω → L') (f : Ω → L) (h : Reads g f) :
    ∃ r : L' → L, ∀ z, r (g z) = f z := by
  refine ⟨fun t => if ht : ∃ z, g z = t then f ht.choose else Classical.arbitrary L,fun z => ?_⟩
  have ht : ∃ w, g w = g z := ⟨z,rfl⟩
  simp only [dite_eq_left ht]
  exact h _ _ ht.choose_spec

variable [Fintype Ω] [Fintype I] [Fintype J]

private theorem sequential_residual (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M)
    (F : I → L → B → ℝ) (G : J → M → A → ℝ)
    (a : J → A) (b : I → B) (c : H) :
    marginal p (fun z => ((fun j => v j z),(fun i => u i z),h z)) (a,b,c) -
      marginal p h c * (∏ i, F i (l i c) (b i)) * (∏ j, G j (r j (b,c)) (a j)) =
      marginal (fun z => p z * ((if (fun j => v j z) = a ∧ (fun i => u i z) = b then 1 else 0) -
        (∏ i, F i (l i (h z)) (b i)) * ∏ j, G j (r j (b,h z)) (a j))) h c := by
  simp only [marginal,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : h z = c <;> simp [he,mul_sub,mul_ite,mul_assoc]

variable [Fintype H] [Fintype H'] [Fintype A] [Fintype B] [Nonempty L] [Nonempty M]

theorem predicted_recode {U V : Type} {ρ : Ω → ℝ}
    {s : I → Ω → U} {t : J → Ω → V} (p : Ω → ℝ) (h : Ω → H) (h' : Ω → H') (u : I → Ω → B)
    (v : J → Ω → A) (l : I → H → L) (r : J → (I → B) × H → M)
    (l' : I → H' → L') (r' : J → (I → B) × H' → M') {ε : ℝ}
    (hs : Predicted ρ s t p h u v l r ε) (hh : Reads h h')
    (hl : ∀ i, Reads (fun z => l' i (h' z)) (fun z => l i (h z)))
    (hr : ∀ j, Reads (fun t : (I → B) × Ω => r' j (t.1,h' t.2))
      (fun t => r j (t.1,h t.2))) :
    Predicted ρ s t p h' u v l' r' ε := by
  obtain ⟨F,G,hF,hF1,hG,hG1,hu,hv,he⟩ := hs
  choose f hf using fun i => recover_input _ _ (hl i)
  choose g hg using fun j => recover_input _ _ (hr j)
  have hg' (j) (b : I → B) (z : Ω) : g j (r' j (b,h' z)) = r j (b,h z) := hg j (b,z)
  refine ⟨fun i t => F i (f i t),fun j t => G j (g j t),
    fun _ _ => hF _ _,fun _ _ => hF1 _ _,fun _ _ => hG _ _,fun _ _ => hG1 _ _,?_,?_,?_⟩
  · intro i z hz
    simp only [hf]
    exact hu i z hz
  · intro j z hz
    simp only [hg']
    exact hv j z hz
  refine le_trans ?_ he
  simp only [tv,Fintype.sum_prod_type]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) (by norm_num)
  let F' := fun i t => F i (f i t)
  let G' := fun j t => G j (g j t)
  have hres := sequential_residual p h' u v l' r' F' G' a b
  unfold F' G' at hres
  simp_rw [hres,sequential_residual p h u v l r F G a b]
  simp only [hf,hg']
  exact fibre_l1_forget _ h h' hh
theorem sequential_recode (p : Ω → ℝ) (h : Ω → H) (h' : Ω → H') (u : I → Ω → B)
    (v : J → Ω → A) (l : I → H → L) (r : J → (I → B) × H → M)
    (l' : I → H' → L') (r' : J → (I → B) × H' → M') {ε : ℝ}
    (hs : Sequential p h u v l r ε) (hh : Reads h h')
    (hl : ∀ i, Reads (fun z => l' i (h' z)) (fun z => l i (h z)))
    (hr : ∀ j, Reads (fun t : (I → B) × Ω => r' j (t.1,h' t.2))
      (fun t => r j (t.1,h t.2))) :
    Sequential p h' u v l' r' ε := by
  obtain ⟨F,G,hF,hF1,hG,hG1,he⟩ := hs
  have h₀ : Predicted (fun _ => 0) (fun _ _ => ()) (fun _ _ => ()) p h u v l r ε :=
    ⟨F,G,hF,hF1,hG,hG1,fun _ _ hz => (lt_irrefl _ hz).elim,
      fun _ _ hz => (lt_irrefl _ hz).elim,he⟩
  exact (predicted_recode p h h' u v l r l' r' h₀ hh hl hr).forget

end UniversalClique.FiniteScore
