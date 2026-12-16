module

public import UniversalClique.TableOrient
public import UniversalClique.PosteriorCoarseDepth

/-!
# Product prediction scores independent of slot placement

For each candidate we compute the scores on the product mixture over
assignments. The right hand side has no slot layout. The site output
is fixed before choosing the candidate and its native rounding.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore FiniteSetup RelativeEntropy
open scoped Classical

variable {n m d k R D t c L : ℕ} {P E X Y : Type}
    [Fintype P] [Fintype E] [Fintype X] [Fintype Y]
    (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (ha : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "emb" => embedTarget f e b (nativeRows t)
local notation "prodLaw" => targetProduct f v p t P E
local notation "mixLaw" => v.mixProduct p b (univ.map a) (t+1)
local notation "obs" => small (Replica.read (D := t+1) (marks A dec mark))

include ha hP hk

set_option synthInstance.maxSize 4096 in
private theorem panel_energy {G : Type} [Fintype G] {r : ℕ} (hL : L ≤ r)
    (S : Finset (Fin m)) (x : MixSpace n d k (t+1) X → G)
    (hx : VisibleInput ((univ.map a).map b) r x) (y : G) :
    energy prodLaw (atom (x ∘ emb) y) (localPanel f a e b test mark S L) =
      energy mixLaw (atom x y) (obs (S.map A) L) := by
  have hsub : S.map A ⊆ (univ.map a).map b := by
    rw [map_map]
    exact map_subset_map.mpr (subset_univ _)
  let h := obs (S.map A) L
  have hvis : VisibleInput ((univ.map a).map b) r h :=
    fun z w he => small_in_block _ _ _ z w (see_block _ hsub hL z w he)
  refine posterior_energy_eq _ _ _ _ _ _ ?_ _
  funext q
  let F := fun z => if (x z,h z) = q then (1 : ℝ) else 0
  have hF : VisibleInput ((univ.map a).map b) r F := by
    intro z w he
    simp only [F,hx z w he,hvis z w he]
  have H := targetProduct_mixed_test f e b (nativeRows t) (univ.map a)
    (fun q => (aligned f a e ha q).2) v p hP hk F hF
  refine Eq.trans ?_ (H.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    by_cases he : (x (emb z),h (emb z)) = q <;>
      simp only [F,h,localPanel,Function.comp_apply] at he ⊢ <;> simp [he]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (x z,h z) = q <;> simp only [F,h] at he ⊢ <;> simp [he]

set_option synthInstance.maxSize 4096 in
theorem pair_energy (i : Pairs m) (y : Bool) :
    energy prodLaw (atom (targetPairBit f test i.val) y)
      (localPanel f a e b test mark (endpoints i) L) =
    energy mixLaw (atom (pair A dec i.val.1 i.val.2) y)
      (obs ((endpoints i).map A) L) := by
  have hx : VisibleInput ((univ.map a).map b) L (pair (D := t+1) A dec i.val.1 i.val.2) := by
    have hs : (endpoints i).map A ⊆ (univ.map a).map b := by
      rw [map_map]
      exact map_subset_map.mpr (subset_univ _)
    intro x z h
    exact TargetBits.pair_reads A dec (fun _ _ => ()) (endpoints i) _ _
      (by simp [endpoints]) (by simp [endpoints]) i.property.ne L x z (see_block _ hs le_rfl x z h)
  have H := panel_energy f a e b test mark ha v p hP hk le_rfl (endpoints i) _ hx y
  rw [show pair A dec i.val.1 i.val.2 ∘ emb = targetPairBit f test i.val from
    funext (embed_pair f a e b test (aligned f a e ha) i)] at H
  exact H

set_option synthInstance.maxSize 4096 in
theorem site_energy (ht : SymmetricTests test) (hc : c ≤ t) (i : Fin m) (y : Site (Fin m) c) :
    energy prodLaw (atom (bothBits f test c i) y) (localPanel f a e b test mark {i} L) =
    energy mixLaw (atom (TargetBits.site A dec c i) y) (obs (({i} : Finset (Fin m)).map A) L) := by
  have hi : A i ∈ (univ.map a).map b := by
    rw [map_map]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rw [← twoWay_eq f a e b test ha ht hc i]
  exact panel_energy f a e b test mark ha v p hP hk (le_max_right c L) {i} _
    (see_site A dec i hi (le_max_left c L)) y

end UniversalClique.Native.Table
