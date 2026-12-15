module

public import UniversalClique.MixtureCost
public import UniversalClique.Prefix
public import BoundedArity.UniformEntropy

/-!
# Uniformly mixing over prefix lengths and permutations

Both indices of the selected setup are public. The same mixture therefore
realizes the arithmetic mean for every dependence and message cost.
-/

@[expose] public section

namespace UniversalClique.UniformPrefix

open BoundedArity

theorem uniform_avg {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∑ i, (uniformPMF I i).toReal * f i = (∑ i, f i) / (Fintype.card I : ℝ) := by
  simp only [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Choose a uniform prefix length and a uniform permutation independently.
The two cost identities hold simultaneously for all choices of arguments. -/
theorem mix_exists {k : ℕ} (hk : 0 < k)
    (u : Fin k → Equiv.Perm (Fin (4 * k)) → Setup k)
    (hu : ∀ r π, (u r π).Implements) :
    ∃ v : Setup k, v.Implements ∧
      (∀ i j A, v.dependence i j A =
        (∑ r : Fin k, Prefix.mean (fun π => (u r π).dependence i j A)) / (k : ℝ)) ∧
      (∀ T i A, v.messageCost T i A =
        (∑ r : Fin k, Prefix.mean (fun π => (u r π).messageCost T i A)) / (k : ℝ)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let v := fun r => Setup.mix (uniformPMF (Equiv.Perm (Fin (4 * k)))) (u r)
  refine ⟨Setup.mix (uniformPMF (Fin k)) v,
    Setup.mix_implements _ _ (fun r => Setup.mix_implements _ _ (hu r)), ?_, ?_⟩
  · intro i j A
    simp only [v, Setup.mix_dependence, uniform_avg, Prefix.mean, Fintype.card_fin]
  · intro T i A
    simp only [v, Setup.mix_messageCost, uniform_avg, Prefix.mean, Fintype.card_fin]

end UniversalClique.UniformPrefix
