module

public import UniversalClique.JointLift
public import UniversalClique.JointCondition

/-!
# The conditional copy of a perfect scheme

On each positive atom of the base coalition, the key holders realize
the old rule with the original secret still fair. An unconditional
bound on the sum of costs then applies to the conditional increments.
-/

@[expose] public section
noncomputable section
namespace UniversalClique.JointLift

open BoundedArity Finset
open scoped ENNReal

variable {P : Type} [Fintype P] [Encodable P] (a : AccessStructure P) (d : Deal (Players P))
  (hd : d.Perfect (rule a.Authorized)) (A : Start P)

abbrev Values (d : Deal (Players P)) (A : Start P) :=
  ∀ i : base A, d.Alphabet i.val

def copy (h : d.Perfect (rule a.Authorized)) (A : Start P) (z : Values d A)
    (hz : d.μ.map (d.view (base A)) z ≠ 0) : Deal P where
  Ω := d.Ω
  countableΩ := d.countableΩ
  μ := given d.μ (d.view (base A)) z
  secret := d.secret
  fair := given_fair _ _ _ (h.2 _ (base_private a A)) z hz
  Alphabet i := d.Alphabet (key A i)
  countableAlphabet i := d.countableAlphabet (key A i)
  share i := d.share (key A i)

theorem copy_perfect (z : Values d A) (hz : d.μ.map (d.view (base A)) z ≠ 0) :
    (copy a d hd A z hz).Perfect a.Authorized := by
  let q := copy a d hd A z hz
  have he (T : Finset P) (w v : d.Ω) :
      d.view (coalition A T) w = d.view (coalition A T) v ↔
        d.view (base A) w = d.view (base A) v ∧ q.view T w = q.view T v := by
    erw [d.view_eq_iff, d.view_eq_iff, q.view_eq_iff]
    constructor
    · exact fun h => ⟨fun i hi => h i (mem_union_left _ hi),
        fun i hi => h _ (mem_union_right _ (mem_image_of_mem _ hi))⟩
    · rintro ⟨hb,ht⟩ i hi
      rcases mem_union.mp hi with hi|hi
      · exact hb i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact ht j hj
  constructor
  · intro T ht
    apply (recovers_iff_support _ _ _).mpr
    intro w hw v hv eq
    obtain ⟨h₁,e₁⟩ := given_support d.μ (d.view (base A)) z hz w hw
    obtain ⟨h₂,e₂⟩ := given_support d.μ (d.view (base A)) z hz v hv
    exact (recovers_iff_support _ _ _).mp (hd.1 _ ((exact_copy a A T).mpr ht))
      w h₁ v h₂ ((he T w v).mpr ⟨e₁.trans e₂.symm,eq⟩)
  · intro T ht
    apply given_private d.μ (d.view (base A)) d.secret (q.view T) _ z hz
    apply (hd.2 _ (mt (exact_copy a A T).mp ht)).of_factors
    exact fun w v e => Prod.ext ((he T w v).mp e).1 ((he T w v).mp e).2

/-- The expected cost of each key in a copy, including zero mass for null atoms. -/
def charge (d : Deal (Players P)) (A : Start P) (i : P) : ℝ≥0∞ :=
  ∑' z, d.μ.map (d.view (base A)) z *
    pmfEntropy ((given d.μ (d.view (base A)) z).map (d.share (key A i)))

include hd in
theorem charge_sum (b : ℕ) (hard : ∀ q : Deal P, q.Perfect a.Authorized → ↑b < q.total) :
    ↑b ≤ ∑ i, charge d A i := by
  let p := d.μ.map (d.view (base A))
  calc
    (b : ℝ≥0∞) = ∑' z, p z * b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' i, charge d A i := by
      unfold charge
      rw [tsum_comm (f := fun i z => p z *
        pmfEntropy ((given d.μ (d.view (base A)) z).map (d.share (key A i))))]
      apply tsum_le_tsum
      intro z
      dsimp only
      rw [tsum_fintype, ← Finset.mul_sum]
      by_cases hz : p z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (hard _ (copy_perfect a d hd A z hz)).le bot_le
    _ = ∑ i, charge d A i := tsum_fintype _

theorem charge_eq (hμ : pmfEntropy d.μ ≠ ⊤) (i : P) :
    d.H (insert (key A i) (base A)) = d.H (base A) + (charge d A i).toReal ∧
    charge d A i ≠ ⊤ := by
  let j := fun w => (d.view (base A) w, d.share (key A i) w)
  have hfin := pmfEntropy_map_ne_top d.μ j hμ
  have eq : pmfEntropy (d.μ.map j) =
      pmfEntropy (d.μ.map (d.view (base A))) + charge d A i :=
    given_entropy d.μ (d.view (base A)) (d.share (key A i))
  rw [eq] at hfin
  obtain ⟨hf,hg⟩ := ENNReal.add_ne_top.mp hfin
  refine ⟨?_,hg⟩
  have h : d.H (insert (key A i) (base A)) = pmfEntropyReal (d.μ.map j) := by
    apply entropy_of_same_fibers d.μ hμ
    intro w v
    simp [j, d.view_eq_iff, and_comm]
  rw [h, pmfEntropyReal, eq, ENNReal.toReal_add hf hg]
  rfl

end UniversalClique.JointLift
