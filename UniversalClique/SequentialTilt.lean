module

public import UniversalClique.LocalProducts
public import UniversalClique.RevealMark

/-!
# Transferring the two decoder layers to a tilted experiment

Only the joint observation of the two decoder layers and their common
base has to approximate the reweighted law. A bounded weight read from
that base leaves both local kernels unchanged. Replacing the tilted
base by the true one costs at most the original joint discrepancy.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω H A B : Type} [Fintype Ω] [Fintype H] [Fintype A] [Fintype B]

omit [Fintype Ω] [Fintype H] in
private theorem read_weight (h : Ω → H) (w : Ω → ℝ) (C : ℝ) (hw : Reads h w)
    (hb : ∀ z, |w z| ≤ C) (hc : 0 ≤ C) :
    ∃ f : H → ℝ, (∀ z, w z = f (h z)) ∧ ∀ t, |f t| ≤ C := by
  let f (t : H) := if e : ∃ z, h z = t then w e.choose else 0
  refine ⟨f,fun z => ?_,fun t => ?_⟩
  · have he : ∃ y, h y = h z := ⟨z,rfl⟩
    rw [show f (h z) = w he.choose from dite_eq_left he]
    exact hw z _ he.choose_spec.symm
  unfold f
  split
  · exact hb _
  simpa using hc

omit [Fintype H] in
private theorem weight_mass (p w : Ω → ℝ) (h : Ω → H) (f : H → ℝ)
    (he : ∀ z, w z = f (h z)) (t : H) :
    marginal (fun z => p z * w z) h t = marginal p h t * f t := by
  rw [marginal,marginal,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : h z = t <;> simp [he,e]

private theorem weight_tv (p q f : H → ℝ) (C : ℝ) (hb : ∀ t, |f t| ≤ C) :
    tv (fun t => p t * f t) (fun t => q t * f t) ≤ C * tv p q := by
  rw [tv,tv,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by norm_num)
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

private theorem transfer_two (p q w : Ω → ℝ) (h : Ω → H) (u : Ω → B) (v : Ω → A)
    (F : H → B → ℝ) (G : B × H → A → ℝ)
    (hF : ∀ t b, 0 ≤ F t b) (hF1 : ∀ t, ∑ b, F t b = 1)
    (hG : ∀ t a, 0 ≤ G t a) (hG1 : ∀ t, ∑ a, G t a = 1)
    (ε δ C : ℝ)
    (hs : tv (marginal p (fun z => (v z,u z,h z)))
      (ArmRepair.attach (ArmRepair.attach (marginal p h) F) G) ≤ ε)
    (hw : Reads h w) (hb : ∀ z, |w z| ≤ C) (hc : 0 ≤ C)
    (ht : tv (marginal q (fun z => (v z,u z,h z)))
      (marginal (fun z => p z * w z) (fun z => (v z,u z,h z))) ≤ δ) :
    tv (marginal q (fun z => (v z,u z,h z)))
      (ArmRepair.attach (ArmRepair.attach (marginal q h) F) G) ≤ C * ε + 2 * δ := by
  let x (z : Ω) := (v z,u z,h z)
  let y (a : A × B × H) := a.2.2
  let s (z : Ω) := p z * w z
  let model (r : Ω → ℝ) := ArmRepair.attach (ArmRepair.attach (marginal r h) F) G
  have hbase (r : Ω → ℝ) : marginal (marginal r x) y = marginal r h :=
    funext (@marginal_comp Ω (A × B × H) H _ _ (Classical.typeDecidableEq _) r x y)
  have hdist : tv (model s) (model q) ≤ δ := by
    unfold model
    rw [ArmRepair.attach_change _ _ G hG hG1, ArmRepair.attach_change _ _ F hF hF1,
      ← hbase s, ← hbase q]
    refine (ArmRepair.contract _ _ y).trans ?_
    have symm (a b : A × B × H → ℝ) : tv a b = tv b a := by simp only [tv,abs_sub_comm]
    rw [symm]
    exact ht
  obtain ⟨f,he,hf⟩ := read_weight h w C hw hb hc
  have hx : marginal s x = fun a => marginal p x a * f (y a) :=
    funext (weight_mass p w x (f ∘ y) he)
  have hm : model s = fun a => model p a * f (y a) := by
    funext a
    change marginal s h a.2.2 * F a.2.2 a.2.1 * G a.2 a.1 =
      marginal p h a.2.2 * F a.2.2 a.2.1 * G a.2 a.1 * f a.2.2
    rw [show marginal s h a.2.2 = _ from weight_mass p w h f he a.2.2]
    ring
  have herr : tv (marginal s x) (model s) ≤ C * ε := by
    rw [hx,hm]
    exact (weight_tv (marginal p x) (model p) (f ∘ y) C
      (fun a => hf (y a))).trans (mul_le_mul_of_nonneg_left hs hc)
  refine (ArmRepair.triangle _ (marginal s x) _).trans (add_le_add ht
    ((ArmRepair.triangle _ (model s) _).trans (add_le_add herr hdist)) |>.trans_eq ?_)
  ring

variable {I J L M : Type} [Fintype I] [Fintype J]

/-- Both stages use the same local inputs as before. The tilt need not
be readable from an individual input. Its visibility to the joint base
is sufficient. -/
theorem predicted_tilt {U V : Type} {ρ : Ω → ℝ}
    {s : I → Ω → U} {t : J → Ω → V} (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (q w : Ω → ℝ) (ε δ C : ℝ)
    (hs : Predicted ρ s t p h u v l r ε) (hw : Reads h w) (hb : ∀ z, |w z| ≤ C) (hc : 0 ≤ C)
    (ht : tv (marginal q (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (marginal (fun z => p z * w z) (fun z => ((fun j => v j z),(fun i => u i z),h z))) ≤ δ) :
    Predicted ρ s t q h u v l r (C * ε + 2 * δ) := by
  obtain ⟨F,G,hF,hF1,hG,hG1,hu,hv,hs⟩ := hs
  refine ⟨F,G,hF,hF1,hG,hG1,hu,hv,?_⟩
  refine transfer_two p q w h (fun z i => u i z) (fun z j => v j z)
    (fun t b => ∏ i, F i (l i t) (b i)) (fun t a => ∏ j, G j (r j t) (a j))
    (fun _ _ => prod_nonneg fun _ _ => hF _ _ _) ?_
    (fun _ _ => prod_nonneg fun _ _ => hG _ _ _) ?_ ε δ C hs hw hb hc ht
  · intro t
    rw [← Fintype.prod_sum (κ := fun _ : I => B) (fun i => F i (l i t))]
    simp only [hF1,prod_const_one]
  intro t
  rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun j => G j (r j t))]
  simp only [hG1,prod_const_one]
theorem sequential_tilt (p : Ω → ℝ) (h : Ω → H) (u : I → Ω → B) (v : J → Ω → A)
    (l : I → H → L) (r : J → (I → B) × H → M) (q w : Ω → ℝ) (ε δ C : ℝ)
    (hs : Sequential p h u v l r ε) (hw : Reads h w) (hb : ∀ z, |w z| ≤ C) (hc : 0 ≤ C)
    (ht : tv (marginal q (fun z => ((fun j => v j z),(fun i => u i z),h z)))
      (marginal (fun z => p z * w z) (fun z => ((fun j => v j z),(fun i => u i z),h z))) ≤ δ) :
    Sequential q h u v l r (C * ε + 2 * δ) := by
  obtain ⟨F,G,hF,hF1,hG,hG1,he⟩ := hs
  have h₀ : Predicted (fun _ => 0) (fun _ _ => ()) (fun _ _ => ()) p h u v l r ε :=
    ⟨F,G,hF,hF1,hG,hG1,fun _ _ hz => (lt_irrefl _ hz).elim,
      fun _ _ hz => (lt_irrefl _ hz).elim,he⟩
  exact (predicted_tilt p h u v l r q w ε δ C h₀ hw hb hc ht).forget

end UniversalClique.FiniteScore
