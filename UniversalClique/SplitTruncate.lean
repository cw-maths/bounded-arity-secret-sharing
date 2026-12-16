module

public import UniversalClique.DoubleClip
public import UniversalClique.SplitMixturePredictor

/-!
# A uniformly bounded approximation to the split experiment

Fix the total number of targets and outsiders. Select one grid of
rounded native scores and two density caps before the setup is given.
The first factor is visible in a single positive row and the native
zero copies. The second uses no target zero copy and can be hidden.
All errors refer to the joint random assignment experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteSetup

open Finset FiniteScore RelativeEntropy
open scoped Classical

theorem split_truncation (t : ℕ) (ht : 3 ≤ t) (C ε : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ (n d : ℕ) (L : Finset ℝ) (r : ℝ → ↥L) (M : ℝ), t ≤ n ∧ 0 < d ∧ 0 < M ∧
      ∀ k ≥ Fintype.card (Role n d), ∀ (X : Type) [Fintype X] (v : FiniteSetup k X),
        v.setup.Within C → ∀ p, v.Marginals p →
        ∀ (b : Sample n d k) (U : Finset (Fin n)) (T B : Finset (Role n d)) (D : ℕ),
          U.card = t → T ∪ B = native d U → 2 ≤ T.card → 0 < D →
          ∃ R A : MixSpace n d k D X → ℝ,
            Replica.VisibleInput (B.map b) 0 R ∧
            Reads (Replica.block (Replica.read (fun _ => v.mixMark p b U r)) univ 1) A ∧
            (∀ z, 0 ≤ R z ∧ R z ≤ 1) ∧ (∀ z, 0 ≤ A z ∧ A z ≤ M) ∧
            (∑ z, |v.mixSplit p b T B D z - v.mixProduct p b T D z * (A z * R z)|) ≤ ε := by
  let H := C * (t : ℝ)^2 + Real.log 2 * (C * t)
  have hg := BoundedArity.log_two_pos
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨K,δ,hK,hδ,hclip⟩ := double_clip H ε hH hε
  obtain ⟨n,d,L,r,hn,hd,design⟩ := design_for_split t ht C δ hc hδ
  have hk := zero_lt_one.trans hK
  refine ⟨n,d,L,r,K*K,hn,hd,by positivity,?_⟩
  intro k hm X _ v hw p hp b U T B D hu hf ht' hD
  let _ : Nonempty (Sample n d k) := ⟨b⟩
  let j : Fin D := ⟨0,hD⟩
  obtain ⟨f,hr,he⟩ := design k hm X v hw p hp U hu
  let l := v.mixLikelihood p b T B D
  let w := v.mixRatio b T B D
  let g := mixPredict b U f j
  let R := fun z => min K (w z) / K
  let A := fun z => min K (max 0 (g z)) * K
  refine ⟨R,A,?_,?_,?_,?_,?_⟩
  · intro z z' e
    exact congrArg (fun x => min K x / K) (v.mixRatio_visible b T B D z z' e)
  · intro z z' e
    exact congrArg (fun x => min K (max 0 x) * K)
      (v.mixPredictor_block p b U r Subtype.val f hr j z z' e)
  · intro z
    exact ⟨div_nonneg (le_min hk.le (v.mixRatio_nn b T B D z)) hk.le,
      (div_le_one hk).mpr (min_le_left _ _)⟩
  · intro z
    exact ⟨mul_nonneg (le_min hk.le (le_max_left _ _)) hk.le,
      mul_le_mul_of_nonneg_right (min_le_left _ _) hk.le⟩
  have hsize : (T ∪ B).card = t := by rw [hf,native,card_map,hu]
  have hB : (B.card : ℝ) ≤ t := by
    exact_mod_cast (card_le_card (subset_union_right (s₁ := T) (s₂ := B))).trans_eq hsize
  have hcost := v.mixNative_cost p b T B D hp hc hw
  rw [hsize] at hcost
  have hcost' : kl (v.mixSplit p b T B D) (v.mixNative p b T B D) ≤ H :=
    (v.mixSplit_cost p b T B D hp hw ht').trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hc) hg.le).trans
        (le_add_of_nonneg_left (by positivity)))
  have err := hclip _ (v.mixProduct p b T D) l w g
    (Replica.product_nn _ _ (v.mixLatent_nn T) (fun _ _ => hp.nonneg _ _))
    (Replica.product_sum _ _ (v.mixLatent_sum T) (fun _ _ => hp.norm _ _))
    (v.mixLikelihood_nn p b T B D hp) (v.mixRatio_nn b T B D)
  have heq (z) : A z * R z = min K (max 0 (g z)) * min K (w z) := by
    unfold A R
    rw [mul_assoc,mul_div_cancel₀ _ hk.ne']
  dsimp only [l,w] at err
  simp only [← fun z => congrFun (v.mixNative_eq p b T B D) z,
    ← fun z => congrFun (v.mixSplit_eq p b T B D) z] at err
  simp_rw [heq]
  exact err (v.mixNative_sum p b T B D hp) (v.mixSplit_sum p b T B D hp)
    (hcost.trans (le_add_of_nonneg_right (by positivity))) hcost'
    ((v.mixPredictor_error p b U f j T B hp hf).trans_le he)

end UniversalClique.FiniteSetup
