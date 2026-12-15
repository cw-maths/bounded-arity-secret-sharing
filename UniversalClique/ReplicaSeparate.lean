module

public import UniversalClique.ReplicaProduct
public import UniversalClique.ReplicaView
public import UniversalClique.FibreKernel
public import UniversalClique.StableDepth
public import UniversalClique.PackedScores

/-!
# Separating a finite hidden output from the full replica display

An output can depend on the public variable, the zero copies at retained
sites and a fixed initial segment of the probes. It need not appear in
any displayed mark. A fresh swap fixes this output and its local display
while exposing the entire competing display to the next local layer.

A single depth then suffices to replace the output by its conditional
law given the local display, up to small total variation. The depth
bound is independent of the number of sites and the mark alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {I W X Y Ω A : Type} {D : ℕ} [Fintype I]

/-- Visibility in the unprocessed inputs, before the choice of marks. -/
def VisibleInput (S : Finset I) (e : ℕ) (x : Space I W X D → A) : Prop :=
  Reads (block (read (fun _ w u => (w,u))) S e) x

theorem block_refines (m : Marks I Ω Y D) (S : Finset I) {e d : ℕ} (he : e ≤ d) :
    Reads (block m S d) (block m S e) :=
  display_reads m fun _ _ ha => ⟨old_mono he ha.1,ha.2⟩

theorem block_exposed [DecidableEq I] (m : Marks I Ω Y D) (S : Finset I)
    (d : Fin D) (σ : Equiv.Perm Ω)
    (hm : ∀ b a z, m b a (σ z) = m b (move S d a) z) :
    Reads (block m S (d.val+1)) (block m univ d.val ∘ σ) := by
  intro z z' h
  refine (display_eq m).mpr fun b a ha => ?_
  rw [hm, hm]
  refine (display_eq m).mp h b _ ⟨move_old S d ha.1,?_⟩
  rw [move_zeros S d ha.1]
  exact inter_subset_right

theorem visible_swap [DecidableEq I] (r : W → ℝ) (p : W → I → X → ℝ)
    (f : Bool → W → (I → Option X) → Y) (S : Finset I) {e : ℕ} (d : Fin D)
    (he : e ≤ d.val) (x : Space I W X D → A) (hx : VisibleInput S e x) :
    ∃ σ : Equiv.Perm (Space I W X D), (∀ z, product r p (σ z) = product r p z) ∧
      (∀ z, x (σ z) = x z) ∧
      ∀ b a z, read f b a (σ z) = read f b (move S d a) z := by
  obtain ⟨σ,hp,hσ⟩ := product_swap r p (fun b w u => ((w,u), f b w u)) S d
  refine ⟨σ,hp,fun z => hx _ _ ?_,fun b a z => congrArg Prod.snd (hσ b a z)⟩
  have hraw (b a z) := congrArg Prod.fst (hσ b a z)
  exact block_fixed (read (fun _ w u => (w,u))) S d σ hraw he z

variable [Fintype A] [DecidableEq I]

/-- Compare the joint law to sampling a fresh output from the smaller
observation while keeping the full display unchanged. -/
def Separated [Fintype Ω] [Fintype Y] (q : Ω → ℝ) (m : Marks I Ω Y D)
    (S : Finset I) (d : ℕ) (x : Ω → A) (ε : ℝ) : Prop :=
  MergeUpper.tv (marginal q (fun z => (x z,block m univ d z)))
    (fun w => marginal (fun z => q z * kernel q x (block m S d) z w.1) (block m univ d) w.2) ≤ ε

theorem separate (A : Type) [Fintype A] (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, e < D₀ ∧ ∀ D ≥ D₀, ∀ (I W X Y : Type) [Fintype I] [DecidableEq I]
      [Fintype W] [Fintype X] [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ)
      (f : Bool → W → (I → Option X) → Y) (S : Finset I) (x : Space I W X D → A),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i a, 0 ≤ p w i a) →
      (∀ w i, ∑ a, p w i a = 1) → VisibleInput S e x →
      ∃ d : Fin D, e ≤ d.val ∧ d.val < D₀ ∧ Separated (product r p) (read f) S d.val x ε := by
  let N := Fintype.card A
  let η := ε / ((N : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨M,hM,H⟩ := stable_depth N η hη
  refine ⟨e+M,by omega,?_⟩
  intro D hD I W X Y _ _ _ _ _ r p f S x hr hr1 hp hp1 hx
  let q := product (D := D) r p
  let m := read (D := D) f
  let X' := fun a => atom x a
  let h := fun _a : A => fun j : ℕ => block m S (e+j)
  have hq : ∀ z, 0 ≤ q z := product_nn r p hr hp
  have hq1 : ∑ z, q z = 1 := product_sum r p hr1 hp1
  have hmono (a j) : Reads (h a (j+1)) (h a j) := block_refines m S (by omega)
  obtain ⟨j,hj⟩ := H A univ (fun a i => energy q (X' a) (h a i)) (by simp [N])
    (energy_bounds q X' h univ hq hq1 (fun a _ => atom_bounds x a))
    (fun a _ => energy_mono q X' h hq hmono a)
  let d : Fin D := ⟨e+j.val,by omega⟩
  have he : e ≤ d.val := Nat.le_add_right _ _
  obtain ⟨σ,hσ,hxσ,hm⟩ := visible_swap r p f S d he x hx
  refine ⟨d,he,by simp [d],?_⟩
  have hs : (Fintype.card A : ℝ) * η / 2 ≤ ε := by
    have hle := mul_le_mul_of_nonneg_right
      (show (Fintype.card A : ℝ) ≤ (N : ℝ) + 1 from le_add_of_nonneg_right zero_le_one) hη.le
    have ht : ((N : ℝ) + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hle,ht,hε]
  refine (kernel_tv q x (block m S d.val) (block m univ d.val) η ?_).trans hs
  intro a g hg hb
  have hr' : Reads (block m S (d.val+1)) (g ∘ σ) :=
    fun z z' hzz => hg _ _ (block_exposed m S d σ hm _ _ hzz)
  refine (swap_bound q (atom x a) _ _ g σ hq hq1 hσ
    (fun z => by simp only [atom,hxσ]) (block_fixed m S d σ hm le_rfl)
    hr' (block_refines m S (Nat.le_succ _)) hb zero_le_one).trans ?_
  rw [one_mul]
  exact hj a (mem_univ _)

end UniversalClique.Replica
