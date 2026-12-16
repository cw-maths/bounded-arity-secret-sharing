module

public import UniversalClique.ReplicaSeparate
public import UniversalClique.DecoderLayers
public import UniversalClique.SequentialTilt

/-!
# Projecting a hidden part of a density by exchanging fresh copies

The bounded multiplier A is readable from the display. The second
factor R can use the raw latent variable, outside zero copies and
old probes. It need not be measurable on any display. After projection
to the entire test, its conditional mean on the outside block suffices,
at a cost controlled by a single scalar energy increment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy MergeUpper
open scoped Classical

variable {I W X Y V : Type} [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype X] {D : ℕ}

theorem hidden_tilt [Fintype V] (r : W → ℝ) (p : W → I → X → ℝ)
    (f : Bool → W → (I → Option X) → Y) (S : Finset I)
    (R A : Space I W X D → ℝ) (v : Space I W X D → V) {e : ℕ} (k : Fin D)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∑ w, r w = 1)
    (hp : ∀ w i a, 0 ≤ p w i a) (hp1 : ∀ w i, ∑ a, p w i a = 1)
    (he : e ≤ k.val) (hR : VisibleInput S e R)
    (ha : Reads (block (read f) univ k.val) A)
    (hv : Reads (block (read f) univ k.val) v) {C : ℝ}
    (hb : ∀ z, |A z| ≤ C) (hc : 0 ≤ C) :
    let q := product (D := D) r p
    let l := block (read (D := D) f) S
    tv (marginal (fun z => q z * (A z * R z)) v)
      (marginal (fun z => q z * (A z * pred q R (l k.val) z)) v) ≤
      C * Real.sqrt (energy q R (l (k.val+1)) - energy q R (l k.val)) / 2 := by
  intro q l
  obtain ⟨σ,hσ,hRσ,hm⟩ := visible_swap r p f S k he R hR
  let u := fun z => q z * (A z * R z) - q z * (A z * pred q R (l k.val) z)
  have sub (a : V) : marginal (fun z => q z * (A z * R z)) v a -
      marginal (fun z => q z * (A z * pred q R (l k.val) z)) v a = marginal u v a := by
    rw [marginal,marginal,← sum_sub_distrib,marginal]
    exact sum_congr rfl fun z _ => by unfold u; split <;> simp
  rw [tv]
  simp_rw [sub]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply fibre_l1
  intro g hg hg1
  let b := fun z => A z * g z
  have hread : Reads (l (k.val+1)) (b ∘ σ) := by
    intro x y h
    have hxy := block_exposed _ S k σ hm x y h
    exact congrArg₂ (· * ·) (ha _ _ hxy) (hg _ _ (hv _ _ hxy))
  have hh : ∀ z, |b z| ≤ C := fun z => by
    rw [show b z = A z * g z from rfl,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 z)).trans (hb z)
  have eq (z) : u z * g z = q z * ((R z - pred q R (l k.val) z) * b z) := by
    unfold u b
    ring
  simp_rw [eq]
  exact swap_bound q R _ _ b σ (product_nn r p hr hp) (product_sum r p hr1 hp1)
    hσ hRσ (block_fixed _ _ _ σ hm le_rfl) hread
    (block_refines _ _ (Nat.le_succ _)) hh hc

/-- Decoder marks never need an outside key. Even a mark with a
dummy outside entry must be obtainable after deleting that entry. -/
def Ignores (f : Bool → W → (I → Option X) → Y) (S : Finset I) : Prop :=
  ∀ w a b, (∀ i ∉ S, a i = b i) → f true w a = f true w b

omit [Fintype W] [Fintype X] in
theorem block_in_base (f : Bool → W → (I → Option X) → Y) (S : Finset I)
    (hf : Ignores f S) (k : ℕ) :
    Reads (base (read (D := D) f) k) (block (read f) S k) := by
  intro x y h
  apply (display_eq _).mpr
  intro b a ha
  cases b with
  | false => exact (display_eq _).mp h _ _ ⟨ha.1,by simp⟩
  | true =>
    let a' : Address I D := fun i => if i ∈ S then none else a i
    have ho : Old k a' := by
      intro i r hr
      by_cases hi : i ∈ S
      · simp [a',hi] at hr
      exact ha.1 i r (by simpa [a',hi] using hr)
    have hz : zeros a' = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      rw [mem_zeros] at hi
      by_cases hs : i ∈ S
      · simp [a',hs] at hi
      exact hs (ha.2 ((mem_zeros i).mpr (by simpa [a',hs] using hi)))
    have ht (z) : read f true a z = read f true a' z :=
      hf _ _ _ fun i hi => by simp [a',hi]
    rw [ht,ht y]
    exact (display_eq _).mp h _ _ ⟨ho,fun _ => hz⟩

omit [DecidableEq I] in
theorem base_refines {Ω : Type} (m : Marks I Ω Y D) {e k : ℕ} (h : e ≤ k) :
    Reads (base m k) (base m e) :=
  display_reads m fun _ _ ha => ⟨old_mono h ha.1,ha.2⟩

omit [DecidableEq I] in
theorem full_base {Ω : Type} (m : Marks I Ω Y D) (k : ℕ) :
    Reads (block m univ k) (base m k) :=
  display_reads m fun _ _ ha => ⟨ha.1,subset_univ _⟩

end UniversalClique.Replica
