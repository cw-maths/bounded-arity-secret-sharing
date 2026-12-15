module

public import UniversalClique.LabelProjection

/-!
# Screening the labels to the history

First draw a pair record, which may include a label shared by the two
tested sites. Given that record, sample separate private labels from
kernels depending only on each observed site. The failure predicate can
read the whole original record, including its shared label.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ExtraLabels

open RelativeEntropy

variable {Ω X D T : Type*}

def law (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ) (t : Ω × D × D) : ℝ :=
  p t.1 * q (l t.1) t.2.1 * q' (r t.1) t.2.2

def left (l : Ω → X) (t : Ω × D × D) : X × D := (l t.1, t.2.1)

def right (r : Ω → X) (t : Ω × D × D) : X × D := (r t.1, t.2.2)

variable [Fintype Ω] [Fintype D]

def event (F : Ω → Bool) : Finset (Ω × D × D) := Finset.univ.filter fun t => F t.1

def average (q : X → D → ℝ) (f : X × D → ℝ) (x : X) : ℝ :=
  ∑ d, q x d * f (x, d)

/-- Integrate out the private labels even when the integrand contains a
test of the shared label. -/
theorem product_test (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ)
    (w : Ω → ℝ) (f g : X × D → ℝ) :
    (∑ t, law p l r q q' t * (w t.1 * (f (left l t) * g (right r t)))) =
      ∑ z, p z * (w z * (average q f (l z) * average q' g (r z))) := by
  simp only [Fintype.sum_prod_type, law, left, right, average, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem product_event (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ)
    (F : Ω → Bool) (f g : X × D → ℝ) :
    (∑ t ∈ event F, law p l r q q' t * (f (left l t) * g (right r t))) =
      ∑ z, p z * ((if F z then 1 else 0) * (average q f (l z) * average q' g (r z))) := by
  rw [← product_test p l r q q' (fun z => if F z then 1 else 0) f g, event,
    Finset.sum_filter]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero]

theorem product_full (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ)
    (f g : X × D → ℝ) :
    (∑ t, law p l r q q' t * (f (left l t) * g (right r t))) =
      ∑ z, p z * (average q f (l z) * average q' g (r z)) := by
  simpa only [one_mul] using product_test p l r q q' (fun _ => 1) f g

/-- A test using only the original record has the same mass on the
failure event before and after extending the two observations. -/
theorem event_sum (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ) (F : Ω → Bool)
    (sq : ∀ x, ∑ d, q x d = 1) (sq' : ∀ x, ∑ d, q' x d = 1) (g : Ω → ℝ) :
    (∑ z ∈ event (D := D) F, law p l r q q' z * g z.1) =
      ∑ z, p z * (if F z then g z else 0) := by
  rw [event, Finset.sum_filter]
  simpa only [average, mul_one, sq, sq', mul_ite, mul_zero] using
    product_test p l r q q' (fun z => if F z then g z else 0) (fun _ => 1) (fun _ => 1)

variable [Fintype X] [Fintype T]

private theorem screen_one (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ)
    (F : Ω → Bool) (P : T → ℝ) (L R : T → X × D) (B : Finset T)
    (hp : ∀ z, 0 ≤ p z) (sq' : ∀ x, ∑ d, q' x d = 1)
    (hfull : ∀ f g : X × D → ℝ, (∑ t, P t * (f (L t) * g (R t))) =
      ∑ z, p z * (average q f (l z) * average q' g (r z)))
    (hbad : ∀ f g : X × D → ℝ, (∑ t ∈ B, P t * (f (L t) * g (R t))) =
      ∑ z, p z * ((if F z then 1 else 0) * (average q f (l z) * average q' g (r z)))) :
    Screens P B L R Prod.fst := by
  intro g
  let G := fun z => (if F z then (1 : ℝ) else 0) * average q' g (r z)
  let m := Pool.mean p G l
  refine ⟨m, fun f => ?_⟩
  have hs := hfull (fun x => f x * m x.1) (fun _ => 1)
  have havg (x : X) : average q' (fun _ => 1) x = 1 := by
    simp only [average, mul_one, sq']
  have hpull (x : X) : average q (fun y => f y * m y.1) x = average q f x * m x := by
    simp only [average, Finset.sum_mul, mul_assoc]
  simp only [havg, hpull, mul_one] at hs
  rw [hbad f g, marginal_sum P L (fun x => f x * m x.1), hs]
  calc
    _ = ∑ z, p z * (G z * average q f (l z)) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold G
      ring
    _ = ∑ z, p z * (m (l z) * average q f (l z)) := Pool.isMean hp G l (average q f)
    _ = _ := by simp only [mul_comm]

/-- A product-test characterization suffices on any extended sample space.
The first identity determines the unconditioned endpoint laws. The second
retains the failure event during the projection. -/
theorem screens_of_tests (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ)
    (F : Ω → Bool) (P : T → ℝ) (L R : T → X × D) (B : Finset T)
    (hp : ∀ z, 0 ≤ p z) (sq : ∀ x, ∑ d, q x d = 1) (sq' : ∀ x, ∑ d, q' x d = 1)
    (hfull : ∀ f g : X × D → ℝ, (∑ t, P t * (f (L t) * g (R t))) =
      ∑ z, p z * (average q f (l z) * average q' g (r z)))
    (hbad : ∀ f g : X × D → ℝ, (∑ t ∈ B, P t * (f (L t) * g (R t))) =
      ∑ z, p z * ((if F z then 1 else 0) * (average q f (l z) * average q' g (r z)))) :
    Screens P B L R Prod.fst ∧ Screens P B R L Prod.fst := by
  refine ⟨screen_one p l r q q' F P L R B hp sq' hfull hbad,
    screen_one p r l q' q F P R L B hp sq ?_ ?_⟩
  · intro g f
    simpa only [mul_comm] using hfull f g
  · intro g f
    simpa only [mul_comm] using hbad f g

/-- The explicit independent private-label extension supplies both
hypotheses of `clipping_bound_projected`. -/
theorem screens (p : Ω → ℝ) (l r : Ω → X) (q q' : X → D → ℝ) (F : Ω → Bool)
    (hp : ∀ z, 0 ≤ p z) (sq : ∀ x, ∑ d, q x d = 1) (sq' : ∀ x, ∑ d, q' x d = 1) :
    Screens (law p l r q q') (event F) (left l) (right r) Prod.fst ∧
    Screens (law p l r q q') (event F) (right r) (left l) Prod.fst :=
  screens_of_tests p l r q q' F _ _ _ _ hp sq sq'
    (product_full p l r q q') (product_event p l r q q' F)

end UniversalClique.ExtraLabels
