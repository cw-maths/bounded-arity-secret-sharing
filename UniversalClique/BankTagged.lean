module

public import UniversalClique.BankCoupling
public import UniversalClique.TaggedPair

/-!
# Preserving a shared edge label under external updates

The external arms are sampled independently at the two endpoints
given their core observations. Integrate them out while carrying an
arbitrary test of the shared label. Both conditional mean identities
and the law of the tagged edge then follow from those of the core.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.BankCoupling

open RelativeEntropy TaggedPair

variable {Y Z V A L U W : Type} [Fintype Z] [Fintype U] [Fintype W]
    {r : Z → ℝ} {l u : Z → Y} {lab : Z → L} {va vb : Y → V × A}

/-- A weight on the core record commutes with integration of both banks. -/
theorem integrate_weighted (r : Z → ℝ) (l u : Z → Y) (v v' : Y → V)
    (F G : V → U → ℝ) (D E : V → W → ℝ) (f g : Y × U × W → ℝ) (h : Z → ℝ) :
    (∑ z, pair r l u v v' F G D E z * (f (left l z) * g (right u z) * h z.1)) =
      ∑ z, r z * (average v F D f (l z) * average v' G E g (u z) * h z) := by
  refine Eq.trans ?_ ((integrate_pair (fun z => r z * h z) l u v v' F G D E f g).trans ?_)
  · apply Finset.sum_congr rfl
    intro z _
    unfold pair
    ring
  · apply Finset.sum_congr rfl
    intro z _
    ring

variable [Fintype Y]

private theorem lift_side {T : Type} [Fintype T]
    (hs : Side r l u lab va) (v v' : Y → V) (F G : V → U → ℝ) (D E : V → W → ℝ)
    (sG : ∀ t, ∑ x, G t x = 1) (sE : ∀ t, ∑ x, E t x = 1)
    (p : T → ℝ) (i j : T → Y × U × W) (label : T → L)
    (hp : ∀ (f g : Y × U × W → ℝ) (h : L → ℝ),
      (∑ z, p z * (f (i z) * g (j z) * h (label z))) =
        ∑ z, r z * (average v F D f (l z) * average v' G E g (u z) * h (lab z))) :
    Side p i j label (fun x => va x.1) := by
  intro g h
  obtain ⟨M,hm⟩ := hs (average v' G E g) h
  refine ⟨M, fun f => (hp f g h).trans ((hm _).trans ?_)⟩
  have he := hp (fun x => f x * M (va x.1)) (fun _ => 1) (fun _ => 1)
  rw [average_core v' G E sG sE (fun _ => 1),
      average_mul_core v F D f (fun y => M (va y))] at he
  simp only [mul_one] at he
  rw [marginal_sum r l (fun y => average v F D f y * M (va y)),
    marginal_sum p i (fun x => f x * M (va x.1))]
  exact he.symm

/-- Arbitrary normalized external updates preserve both sides and the
full tagged edge law. -/
theorem tagged [Fintype V] [Fintype A] [Fintype L]
    {w w' : V → ℝ} {edge : V → V → A × A × L → ℝ}
    (h : Side r l u lab va ∧ Side r u l lab vb ∧ Edge r l u lab va vb w w' edge)
    (v v' : Y → V) (F G : V → U → ℝ) (D E : V → W → ℝ)
    (sF : ∀ t, ∑ x, F t x = 1) (sG : ∀ t, ∑ x, G t x = 1)
    (sD : ∀ t, ∑ x, D t x = 1) (sE : ∀ t, ∑ x, E t x = 1) :
    Side (pair r l u v v' F G D E) (left l) (right u)
      (fun z => lab z.1) (fun x => va x.1) ∧
    Side (pair r l u v v' F G D E) (right u) (left l)
      (fun z => lab z.1) (fun x => vb x.1) ∧
    Edge (pair r l u v v' F G D E) (left l) (right u)
      (fun z => lab z.1) (fun x => va x.1) (fun x => vb x.1) w w' edge := by
  have hint := integrate_weighted r l u v v' F G D E
  refine ⟨lift_side h.1 v v' F G D E sG sE _ _ _ _ ?_,
    lift_side h.2.1 v' v G F E D sF sD _ _ _ _ ?_, ?_⟩
  · exact fun f g t => hint f g (fun z => t (lab z))
  · intro f g t
    simpa only [mul_comm] using hint g f (fun z => t (lab z))
  · intro f g t
    refine (hint (fun x => f (va x.1)) (fun x => g (vb x.1)) (fun z => t (lab z))).trans ?_
    rw [average_core v F D sF sD (fun x => f (va x)),
        average_core v' G E sG sE (fun x => g (vb x))]
    exact h.2.2 f g t

end UniversalClique.BankCoupling
