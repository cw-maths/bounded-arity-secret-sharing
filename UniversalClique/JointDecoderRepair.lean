module

public import UniversalClique.DecoderTransport
public import UniversalClique.JointDecoder

/-!
# Repair after splitting the public decoder probes

One choice of the two product predictors works for every truncation
of the site history. The output model samples the public bits from
the outside panel and uses the proposed coarse decoder kernels.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore RelativeEntropy MergeUpper Selective
open scoped Classical

variable {V J I W X Y : Type} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
  [Fintype X] [Fintype Y] {D : ℕ}

omit [Fintype W] [Fintype X] [Fintype Y] in
theorem restrict_active (m : Marks I (Space I W X D) Y D)
    (S T : Finset I) (h : S ⊆ T) (k l : ℕ) (z : Space I W X D) :
    restrictNative S k (block m T l z) = restrictNative S k (block m univ l z) := by
  funext b t
  by_cases ht : Old k t ∧ zeros t ⊆ S
  · simp only [restrictNative,ite_eq_left ht,block,display,ht.2.trans h,subset_univ]
  simp only [restrictNative,ite_eq_right ht]

private theorem keep_inputs {Ω H A L M R : Type} [Fintype Ω] [Fintype H] [Fintype A] [Fintype R]
    {ρ q : Ω → ℝ} {b : Ω → H} {u : V → Ω → A} {v : J → Ω → R} {l : V → H → L}
    {r : J → (V → A) × H → M} {ε : ℝ} (hc : Calibrated ρ q b u v l r ε) (b' : Ω → H)
    (hb : Reads b b') (hl : ∀ i z, l i (b' z) = l i (b z))
    (hr : ∀ j t z, r j (t,b' z) = r j (t,b z)) :
    Calibrated ρ q b' u v l r ε := by
  obtain ⟨F,G,hF,hG,he⟩ := hc
  refine ⟨F,G,?_,?_,le_trans ?_ he⟩
  · simp only [hl]
    exact hF
  · simp only [hr]
    exact hG
  simp only [tv,Fintype.sum_prod_type,sequential_residual,hl,hr]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => fibre_l1_forget _ b b' hb) (by norm_num)

set_option synthInstance.maxSize 4096 in
theorem JointVersionsOn.repair_restricted {s : J → Finset V} {i j : J → V}
    {ρ q : Space I W X D → ℝ} {a : V ↪ I} {dec : V → V → W → X → X → Bool}
    {native : W → (I → Option X) → Y} {S : Finset I} {d k l : ℕ} {ε : ℝ}
    (h : JointVersionsOn s i j ρ q a dec native S d k l ε) (hq : Law q)
    (T : Finset I) (ha : ∀ i, a i ∈ T) :
    let m := read (D := D) (fun _ => native)
    let x := block m T l
    let c := block m S l
    let g := publicBits (D := D) a dec k
    let H := Public V k × Display I Y D
    let baseObs := fun z => (g z,x z)
    let u := site (D := D) a dec d
    let v := fun e => pair (D := D) a dec (i e) (j e)
    let w := fun b : H => marginal (fun z => q z * kernel q g c z b.1) x b.2
    ∃ (F : V → H → Site V d → ℝ)
      (G : J → Public V d × Display I Y D × (V → Option (Site V d)) → Bool → ℝ),
      (∀ b, Version ρ (u b) (fun z => localSite a k b (g z,block m univ l z)) (F b)) ∧
      (∀ e, Version ρ (v e)
        (fun z => localPair a d k (s e) ((fun b => u b z),g z,block m univ l z)) (G e)) ∧
      ∀ (B : Type) [Fintype B] (f : V → Site V d → B)
        (p : H → V → B → ℝ) (P : H → (V → B) → J → Bool → ℝ)
        (τ : ℝ) (force : H → (V → Site V d) → (V → B) → J → Prop),
        (∀ b i, Law (p b i)) → (∀ b y j, Law (P b y j)) → 0 ≤ τ →
        let K := fun b => repair (fun i => F i (localSite a k i b)) (p b) f
          (fun t e => G e (localPair a d k (s e) (t,b))) (P b) τ (force b)
        tv (push (retain K) (marginal q
          (fun z => (((fun e => v e z),(fun i => u i z)),baseObs z))))
          (ArmRepair.attach w (fun b => stages (p b) (P b))) ≤
          2 * ε + (Fintype.card V + Fintype.card J : ℝ) * τ := by
  intro m x c g H baseObs u v w
  obtain ⟨h₁,h₂⟩ := h
  have hx : Reads (block m univ l) x :=
    display_reads _ fun _ _ ht => ⟨ht.1,subset_univ _⟩
  have hs (i : V) (z) :
      localSite a k i (baseObs z) = localSite a k i (g z,block m univ l z) :=
    Prod.ext rfl (restrict_active m _ T (singleton_subset_iff.mpr (ha i)) k l z)
  have hp (e : J) (t : V → Site V d) (z) :
      localPair a d k (s e) (t,baseObs z) =
        localPair a d k (s e) (t,g z,block m univ l z) := by
    have sub : (s e).map a ⊆ T := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := mem_map.mp hr
      exact ha i
    exact Prod.ext rfl (Prod.ext (restrict_active m _ T sub d l z) rfl)
  have hcal := keep_inputs h₂ baseObs
    (fun z w he => Prod.ext (Prod.mk.inj he).1 (hx z w (Prod.mk.inj he).2)) hs hp
  obtain ⟨F,G,hF,hG,hb⟩ := repair_calibrated hq hcal
  simp only [hs,hp] at hF hG
  refine ⟨F,G,hF,hG,?_⟩
  intro B _ f p P τ force hp hP hτ K
  have ht : tv (marginal q baseObs) w ≤ ε :=
    forget_tv q g c (fun z => (block m univ l z,c z)) x
      (fun z w he => hx z w (Prod.mk.inj he).1) ε h₁
  refine (hb B f p P τ force w hp hP hτ).trans ?_
  exact (add_le_add (le_refl _) ht).trans_eq (by ring)

set_option synthInstance.maxSize 4096 in
theorem JointVersionsOn.repair_bound {s : J → Finset V} {i j : J → V}
    {ρ q : Space I W X D → ℝ} {a : V ↪ I} {dec : V → V → W → X → X → Bool}
    {native : W → (I → Option X) → Y} {S : Finset I} {d k l : ℕ} {ε : ℝ}
    (h : JointVersionsOn s i j ρ q a dec native S d k l ε) (hq : Law q) :
    let m := read (D := D) (fun _ => native)
    let x := block m univ l
    let c := block m S l
    let g := publicBits (D := D) a dec k
    let H := Public V k × Display I Y D
    let baseObs := fun z => (g z,x z)
    let u := site (D := D) a dec d
    let v := fun e => pair (D := D) a dec (i e) (j e)
    let w := fun b : H => marginal (fun z => q z * kernel q g c z b.1) x b.2
    ∃ (F : V → H → Site V d → ℝ)
      (G : J → Public V d × Display I Y D × (V → Option (Site V d)) → Bool → ℝ),
      (∀ b, Version ρ (u b) (fun z => localSite a k b (baseObs z)) (F b)) ∧
      (∀ e, Version ρ (v e)
        (fun z => localPair a d k (s e) ((fun b => u b z),baseObs z)) (G e)) ∧
      ∀ (B : Type) [Fintype B] (f : V → Site V d → B)
        (p : H → V → B → ℝ) (P : H → (V → B) → J → Bool → ℝ)
        (τ : ℝ) (force : H → (V → Site V d) → (V → B) → J → Prop),
        (∀ b i, Law (p b i)) → (∀ b y j, Law (P b y j)) → 0 ≤ τ →
        let K := fun b => repair (fun i => F i (localSite a k i b)) (p b) f
          (fun t e => G e (localPair a d k (s e) (t,b))) (P b) τ (force b)
        tv (push (retain K) (marginal q
          (fun z => (((fun e => v e z),(fun i => u i z)),baseObs z))))
          (ArmRepair.attach w (fun b => stages (p b) (P b))) ≤
          2 * ε + (Fintype.card V + Fintype.card J : ℝ) * τ := by
  exact h.repair_restricted hq univ (fun _ => mem_univ _)

end UniversalClique.Replica.TargetBits
