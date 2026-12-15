module

public import UniversalClique.Sample

/-!
# Averaging the helper walk

Choose a stage and a good sample uniformly, independently of the offset
vector and the group. The plan distribution constructed this way precedes
all choices of set function, ordering and targets. Reindexing the finite
sums leaves the same walk estimate for each offset vector.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset BoundedArity PhysicalBudget

private theorem average_reindex {I W S J R : Type}
    [Fintype I] [Fintype W] [Fintype S] [Fintype J] [Fintype R]
    {n : ℕ} [Nonempty (Fin n)] [Nonempty (S × J)] (e : Fin n ≃ I × W)
    (g : S → I → J → R → W → ℝ) :
    (∑ r : R, ∑ l : Fin n, (uniformPMF (Fin n) l).toReal *
      ∑ x : S × J, (uniformPMF (S × J) x).toReal * g x.1 (e l).1 x.2 r (e l).2) =
      (∑ s : S, ∑ i : I, ∑ j : J, ∑ r : R, ∑ w : W, g s i j r w) /
        ((Fintype.card S : ℝ) * Fintype.card J * (Fintype.card I * (Fintype.card W : ℝ))) := by
  simp only [UniformPrefix.uniform_avg, ← sum_div, div_div,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  congr 1
  have h1 (r : R) : (∑ l : Fin n, ∑ x : S × J, g x.1 (e l).1 x.2 r (e l).2) =
      ∑ i, ∑ w, ∑ s, ∑ j, g s i j r w := by
    rw [Equiv.sum_comp e (fun p => ∑ x : S × J, g x.1 p.1 x.2 r p.2)]
    simp only [Fintype.sum_prod_type]
  have h2 (r : R) (i : I) :
      (∑ w, ∑ s, ∑ j, g s i j r w) = ∑ s, ∑ j, ∑ w, g s i j r w := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have h3 (i : I) :
      (∑ r, ∑ s, ∑ j, ∑ w, g s i j r w) = ∑ s, ∑ j, ∑ r, ∑ w, g s i j r w := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  simp_rw [h1, h2]
  rw [sum_comm]
  simp_rw [h3]
  exact sum_comm

private theorem average_walk_bound {k : ℕ} (hk : 2 ≤ k)
    {W : Type} [Fintype W] [Nonempty W] (m c : ℕ) (hm : m ≤ 2 * Fintype.card W)
    (g : (Row k → Offset k) → Stage k → Offset k → Row k → W → ℝ)
    (h : ∀ s, (∑ i, ∑ j, ∑ r, ∑ w, g s i j r w) ≤ (m : ℝ) * (c * (blockSize k : ℝ)^2)) :
    (∑ s, ∑ i, ∑ j, ∑ r, ∑ w, g s i j r w) /
      ((Fintype.card (Row k → Offset k) : ℝ) * Fintype.card (Offset k) *
        (Fintype.card (Stage k) * (Fintype.card W : ℝ))) ≤ 225 * (4 * (k : ℝ)) * c := by
  let _ : Nonempty (Offset k) := ⟨⟨0, width_positive k⟩⟩
  have hp := width_positive k
  have hk' : 0 < k := by omega
  have hw := Fintype.card_pos (α := W)
  have hs := Fintype.card_pos (α := Row k → Offset k)
  have hb : blockSize k = 30 * k * width k := by
    unfold blockSize width choices rows
    rw [show 12 * k = 4 * k * 3 by omega, Nat.pow_mul 2 (4 * k) 3]
  have hm' : (m : ℝ) ≤ 2 * Fintype.card W := by exact_mod_cast hm
  have he : Fintype.card (Stage k) = 2 * k * width k := Fintype.card_fin (stages k)
  have hf : Fintype.card (Offset k) = width k := Fintype.card_fin (width k)
  rw [he, hf]
  apply (div_le_iff₀ (by positivity)).2
  refine (sum_le_sum fun s _ => h s).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, hb]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (by positivity))
    (by positivity)).trans_eq ?_
  push_cast
  ring


/-- The uniform law on good samples and stages gives the desired
message budget once the fixed-offset walk estimate holds. -/
theorem average_plans {k : ℕ} (hk : 2 ≤ k)
    (hgood : Fintype.card (Sample k) ≤ 2 * (good k).card)
    (F : Stage k → ↥(good k) → HelperPlan (canonicalCodec k)) :
    ∃ (n : ℕ) (p : PMF (Fin n)) (f : Fin n → HelperPlan (canonicalCodec k)),
      ∀ (H : Finset (Participant k) → ℝ) (c : ℕ) (π : Equiv.Perm (Row k))
        (T : Row k → Finset (Row k)),
      (∀ s : Row k → Offset k,
        (∑ i : Stage k, ∑ j : Offset k, ∑ r : Row k, ∑ w : ↥(good k),
          (F i w).charge H s j (T r) (π r) ((Prefix.first (rows k) r.val).map π.toEmbedding)) ≤
            (Fintype.card (Sample k) : ℝ) * (c * (blockSize k : ℝ)^2)) →
      (∑ r, HelperPlan.price p f H (T r) (π r)
        ((Prefix.first (rows k) r.val).map π.toEmbedding)) ≤ 225 * (4 * (k : ℝ)) * c := by
  have hp := width_positive k
  have hk' : 0 < k := by omega
  let _ : Nonempty (Offset k) := ⟨⟨0, hp⟩⟩
  let _ : Nonempty (Stage k) := ⟨⟨0, by unfold stages; positivity⟩⟩
  let _ : Nonempty (Label k) := ⟨⟨0, by unfold modulus choices; positivity⟩⟩
  have hs := Fintype.card_pos (α := Sample k)
  have hm : Fintype.card (Sample k) ≤ 2 * Fintype.card ↥(good k) := by
    rwa [Fintype.card_coe]
  let _ : Nonempty ↥(good k) := Fintype.card_pos_iff.mp (by omega)
  let n := Fintype.card (Stage k × ↥(good k))
  let e : Fin n ≃ Stage k × ↥(good k) := (Fintype.equivFin _).symm
  let _ : Nonempty (Fin n) := Nonempty.map e.symm inferInstance
  refine ⟨n, uniformPMF _, fun l => F (e l).1 (e l).2, ?_⟩
  intro H c π T h
  let g := fun (s : Row k → Offset k) (i : Stage k) (j : Offset k) (r : Row k)
    (w : ↥(good k)) => (F i w).charge H s j (T r) (π r)
      ((Prefix.first (rows k) r.val).map π.toEmbedding)
  exact (average_reindex e g).trans_le (average_walk_bound hk _ c hm g h)

end UniversalClique.Walk
