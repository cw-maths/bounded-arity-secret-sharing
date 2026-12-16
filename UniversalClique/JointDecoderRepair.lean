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
  intro m x c g H baseObs u v w
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨F,G,hF,hG,hb⟩ := repair_calibrated hq h₂
  refine ⟨F,G,hF,hG,?_⟩
  intro B _ f p P τ force hp hP hτ K
  have ht : tv (marginal q baseObs) w ≤ ε :=
    forget_tv q g c (fun z => (x z,c z)) x (fun _ _ he => (Prod.mk.inj he).1) ε h₁
  refine (hb B f p P τ force w hp hP hτ).trans ?_
  exact (add_le_add (le_refl _) ht).trans_eq (by ring)

end UniversalClique.Replica.TargetBits
