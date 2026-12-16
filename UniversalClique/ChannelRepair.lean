module

public import UniversalClique.RetainedInputs

/-!
# The repaired decoder law for the physical split channel

Only the real target and outside roles supply zero copies to the
retained panel. The reference estimate allows arbitrary coarse laws,
including those obtained by restricting the public rows.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset Grid Replica TargetBits FiniteScore FiniteSetup RelativeEntropy Selective MergeUpper
open scoped Classical

variable {n m d s k R D t u g r : ℕ} {P E X Y : Type}
    [Fintype X] [Fintype P] [Fintype E] [Fintype Y]
    (hs : s ≤ R) (f : Slots m D ↪ Slots 1 R) (l : ℕ)
    (a : Fin m ↪ Role n d) (B : Finset (Role n d))
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (he : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
      (univ.map a).map (restrictSample e q) = selected f q)
    (hb : ∀ q : Selection P E k R, B.map (restrictSample e q) = outsiders hs f l q)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
    (hf : Placed s f)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "ρ" => v.mixProduct p b (univ.map a) (t+1)
local notation "qref" => v.mixSplit p b (univ.map a) B (t+1)
local notation "obs" => fineBase (D := t+1) A dec mark g r

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 320000 in
include he hb in
theorem channel_ref_repair {ε : ℝ} (hu : u ≤ g) (hg : g ≤ r)
    (h : JointVersions ρ qref A dec mark (B.map b) u g r ε) :
    let obsLaw := marginal ((channel v p t hp hP hk hs f hf l).refLaw v)
      (channelObservations f a B e b test mark u g r)
    let base := Replica.read (D := t+1) (fun _ => mark)
    let x := Replica.block base ((univ.map a ∪ B).map b) r
    let c := Replica.block base (B.map b) r
    let pub := TargetBits.publicBits (D := t+1) A dec g
    let H := SiteArg m k t g Y
    let w := fun y : H => marginal (fun z => qref z * kernel qref pub c z y.1) x y.2
    ∃ (F : Fin m → H → Site (Fin m) u → ℝ)
      (G : Pairs m → PairArg m k t u Y → Bool → ℝ),
      (∀ i, Version ρ (TargetBits.site A dec u i) (fun z => localSite A g i (obs z)) (F i)) ∧
      (∀ i, Version ρ (pair A dec i.val.1 i.val.2)
        (fun z => localPair A u g (endpoints i)
          ((fun j => TargetBits.site A dec u j z),obs z)) (G i)) ∧
      ∀ (Z : Type) [Fintype Z] (project : Fin m → Site (Fin m) u → Z)
        (W : H → Fin m → Z → ℝ) (Q : H → (Fin m → Z) → Pairs m → Bool → ℝ)
        (τ : ℝ), (∀ y i, Law (W y i)) → (∀ y z i, Law (Q y z i)) → 0 ≤ τ →
        let K := fun y => repair (fun i => F i (localSite A g i y)) (W y) project
          (fun z i => G i (localPair A u g (endpoints i) (z,y))) (Q y) τ (fun _ _ _ => False)
        tv (push (retain K) obsLaw) (ArmRepair.attach w (fun y => Selective.stages (W y) (Q y))) ≤
          2 * ε + (Fintype.card (Fin m) + Fintype.card (Pairs m) : ℝ) * τ := by
  have hq : Law qref := ⟨v.mixSplit_nn p b _ _ _ hp,v.mixSplit_sum p b _ _ _ hp⟩
  have ha (i : Fin m) : A i ∈ (univ.map a ∪ B).map b :=
    mem_map.mpr ⟨a i,mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩),rfl⟩
  intro obsLaw base x c pub H w
  have result := JointVersionsOn.repair_restricted h
  have key : (fun x y : Fin k => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  have vertex : (fun x y : Fin m => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  have edge : (fun x y : Pairs m => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Pairs m)) := Subsingleton.elim _ _
  rw [key,vertex,edge] at result
  obtain ⟨F,G,hF,hG,hK⟩ := result hq _ ha
  refine ⟨F,G,hF,hG,?_⟩
  intro Z _ project W Q τ hW hQ hτ K
  have heq := channel_ref_decoder hs f l a B e b test mark he hb v p hp hP hk hf hu hg (t := t)
  unfold obsLaw
  rw [heq]
  have bound := hK Z project W Q τ (fun _ _ _ _ => False) hW hQ hτ
  exact bound

end UniversalClique.Native
