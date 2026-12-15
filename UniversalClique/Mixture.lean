module

public import UniversalClique.Semantics
public import UniversalClique.Setup

/-!
# Public randomization of finitely many setups
The public branch, key values and messages carry their branch index.
No independence between messages for different clique targets is needed.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

variable {I : Type} {Ω : I → Type}

noncomputable def taggedLaw (p : PMF I) (q : ∀ i, PMF (Ω i)) : PMF (Σ i, Ω i) :=
  p.bind fun i => (q i).map (Sigma.mk i)

theorem taggedLaw_apply (p : PMF I) (q : ∀ i, PMF (Ω i)) (i : I) (x : Ω i) :
    taggedLaw p q ⟨i, x⟩ = p i * q i x := by
  classical
  rw [taggedLaw, PMF.bind_apply, tsum_eq_single i]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro y hy
      simp [hy.symm]
  · intro j hj
    rw [PMF.map_apply]
    simp [Ne.symm hj]

theorem taggedLaw_support (p : PMF I) (q : ∀ i, PMF (Ω i)) (i : I) (x : Ω i) :
    (⟨i, x⟩ : Σ i, Ω i) ∈ (taggedLaw p q).support ↔ i ∈ p.support ∧ x ∈ (q i).support := by
  simp [PMF.mem_support_iff, taggedLaw_apply]

private theorem entropy_product_atom {α β : Type} (p : PMF α) (q : PMF β) (i : α) (x : β) :
    pmfEntropyTerm (p i * q x) = q x * pmfEntropyTerm (p i) + p i * pmfEntropyTerm (q x) := by
  unfold pmfEntropyTerm
  rw [ENNReal.toReal_mul, Real.negMulLog_mul, add_div, mul_div_assoc, mul_div_assoc,
    ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (pmf_entropy_summand_nonneg p i))
      (mul_nonneg ENNReal.toReal_nonneg (pmf_entropy_summand_nonneg q x)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (p.apply_ne_top _), ENNReal.ofReal_toReal (q.apply_ne_top _)]

/-- The entropy chain rule for a public branch and an arbitrary conditional law. -/
theorem taggedLaw_entropy (p : PMF I) (q : ∀ i, PMF (Ω i)) :
    pmfEntropy (taggedLaw p q) = pmfEntropy p + ∑' i, p i * pmfEntropy (q i) := by
  unfold pmfEntropy
  rw [tsum_sigma', ← tsum_add]
  apply tsum_congr
  intro i
  simp only [taggedLaw_apply, entropy_product_atom, tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem taggedLaw_private (p : PMF I) (q : ∀ i, PMF (Ω i))
    (b : (Σ i, Ω i) → Bool) {V : Type} (v : (Σ i, Ω i) → V)
    (h : ∀ i, Private (q i) (fun x => b ⟨i, x⟩) (fun x => v ⟨i, x⟩)) :
    Private (taggedLaw p q) b v := by
  intro test
  rw [taggedLaw, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro i
  rw [PMF.map_comp]
  exact congrArg (fun t => p i * t) (h i test)

variable [Fintype I]

theorem taggedLaw_finite (p : PMF I) (q : ∀ i, PMF (Ω i)) (h : ∀ i, pmfEntropy (q i) ≠ ⊤) :
    pmfEntropy (taggedLaw p q) ≠ ⊤ := by
  rw [taggedLaw_entropy, tsum_fintype]
  exact ENNReal.add_ne_top.mpr ⟨pmfEntropy_ne_top p,
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (p.apply_ne_top _) (h i)⟩

namespace Setup

variable {k : ℕ} (p : PMF I) (u : I → Setup k)

/-- Randomly select the branch, reveal it publicly and retain each observation in
a tagged alphabet. The public tag makes the key and message tags redundant. -/
noncomputable def mix : Setup k where
  Ω := Σ i, (u i).Ω
  countableΩ := by
    let : ∀ i, Countable (u i).Ω := fun i => (u i).countableΩ
    infer_instance
  μ := taggedLaw p (fun i => (u i).μ)
  secret x := (u x.1).secret x.2
  fair := by
    intro b
    rw [taggedLaw, PMF.map_bind, PMF.bind_apply]
    simp only [PMF.map_comp, Function.comp_def, Deal.fair, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
  Alphabet j := Σ i, (u i).Alphabet j
  countableAlphabet j := by
    let : ∀ i, Countable ((u i).Alphabet j) := fun i => (u i).countableAlphabet _
    infer_instance
  share j x := ⟨x.1, (u x.1).share j x.2⟩
  entropyFinite := taggedLaw_finite p (fun i => (u i).μ) (fun i => (u i).entropyFinite)
  Public := Σ i, (u i).Public
  countablePublic := by
    let : ∀ i, Countable (u i).Public := fun i => (u i).countablePublic
    infer_instance
  z x := ⟨x.1, (u x.1).z x.2⟩
  Message T := Σ i, (u i).Message T
  countableMessage T := by
    let : ∀ i, Countable ((u i).Message T) := fun i => (u i).countableMessage T
    infer_instance
  msg T x := ⟨x.1, (u x.1).msg T x.2⟩

theorem mix_implements (h : ∀ i, (u i).Implements) : (mix p u).Implements := by
  constructor
  · apply taggedLaw_private
    intro i
    exact (h i).1.postprocess (fun z => (Sigma.mk (β := fun r => (u r).Public) i z.1, fun t => Sigma.mk (β := fun r => (u r).Alphabet t.val) i (z.2 t)))
  intro T hT
  constructor
  · intro j hj l hl hjl
    rw [recovers_iff_support]
    change ∀ x ∈ (taggedLaw p (fun i => (u i).μ)).support, ∀ y ∈
      (taggedLaw p (fun i => (u i).μ)).support, _ → _
    rintro ⟨i, x⟩ hx ⟨i', y⟩ hy he
    have ht : i = i' := congrArg (fun z => Sigma.fst z.1) he
    subst i'
    have hh := (h i).2 T hT
    apply (recovers_iff_support _ _ _).mp (hh.1 j hj l hl hjl) x
      ((taggedLaw_support _ _ _ _).mp hx).2 y ((taggedLaw_support _ _ _ _).mp hy).2
    simpa [mix] using he
  · intro j hj
    apply taggedLaw_private
    intro i
    exact ((h i).2 T hT).2 j hj |>.postprocess (fun z =>
      ((Sigma.mk (β := fun r => (u r).Public) i z.1.1, fun t => Sigma.mk (β := fun r => (u r).Alphabet t.val) i (z.1.2 t)), Sigma.mk (β := fun r => (u r).Message T) i z.2))

end Setup

end UniversalClique
