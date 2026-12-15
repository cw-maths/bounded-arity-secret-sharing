module

public import UniversalClique.CorePair
public import UniversalClique.TaggedPair

/-!
# Tagged tests of the shared edge in the tested pool

The other arms in each endpoint are fresh product draws. Average them
out after replacing the shared coordinates by the arms on the edge.
The factorization keeps an arbitrary test of the pair-only label.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.CorePair

open RelativeEntropy

variable {V I L P : Type}

def label (z : Record V I L P) : P := z.2.2.1.2.2

private abbrev Exposed (V L P : Type) := V × V × (L × L × P)

private def joint (w w' : V → ℝ) (edge : V → V → L × L × P → ℝ)
    (z : Exposed V L P) : ℝ :=
  w z.1 * w' z.2.1 * edge z.1 z.2.1 z.2.2

private def first (z : Exposed V L P) := (z.1,z.2.2.1)
private def second (z : Exposed V L P) := (z.2.1,z.2.2.2.1)

variable [Fintype I] [DecidableEq I] [Fintype L]

private def rest (p : V → I → L → ℝ) (i : I) (f : V × (I → L) → ℝ) (x : V × L) : ℝ :=
  ∑ y : I → L, (∏ k, p x.1 k (y k)) * f (x.1, Function.update y i x.2)

variable {p p' : V → I → L → ℝ}

private theorem rest_mul (p : V → I → L → ℝ) (i : I)
    (f : V × (I → L) → ℝ) (g : V × L → ℝ) (x : V × L) :
    rest p i (fun y => f y * g (y.1,y.2 i)) x = rest p i f x * g x := by
  simp only [rest, Function.update_self, Finset.sum_mul, mul_assoc, Prod.mk.eta]

private theorem rest_one (hs : ∀ v i, ∑ a, p v i a = 1) (i : I) (x : V × L) :
    rest p i (fun _ => 1) x = 1 := by
  simp only [rest, mul_one, ArmProduct.prod_sum hs]

private theorem rest_test (hs : ∀ v i, ∑ a, p v i a = 1) (i : I)
    (f : V × L → ℝ) (x : V × L) : rest p i (fun y => f (y.1,y.2 i)) x = f x := by
  simpa only [one_mul, rest_one hs] using rest_mul p i (fun _ => 1) f x

variable [Fintype V] [Fintype P]
variable {w w' : V → ℝ} {edge : V → V → L × L × P → ℝ}

private theorem tagged_mean (w w' : V → ℝ) (p p' : V → I → L → ℝ)
    (edge : V → V → L × L × P → ℝ) (i j : I) (f g : V × (I → L) → ℝ) (h : P → ℝ) :
    (∑ z, mass w w' p p' edge z * (f (left j z) * g (right i z) * h (label z))) =
    ∑ z, joint w w' edge z *
      (rest p j f (first z) * rest p' i g (second z) * h z.2.2.2.2) := by
  simp only [Fintype.sum_prod_type, mass, left, right, label, joint, rest, first, second,
    Finset.sum_mul, Finset.mul_sum]
  iterate 5 apply Finset.sum_congr rfl; intro _ _
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

/-- Both labelled conditional means and the law of the two exposed
vertex-arm pairs together with the shared label. -/
theorem tagged (i j : I)
    (hw : ∀ v, 0 ≤ w v) (hw' : ∀ v, 0 ≤ w' v)
    (hs : ∀ v i, ∑ a, p v i a = 1) (hs' : ∀ v i, ∑ a, p' v i a = 1)
    (he : ∀ v u e, 0 ≤ edge v u e) :
    TaggedPair.Side (mass w w' p p' edge) (left j) (right i) label (fun x => (x.1,x.2 j)) ∧
    TaggedPair.Side (mass w w' p p' edge) (right i) (left j) label (fun x => (x.1,x.2 i)) ∧
    TaggedPair.Edge (mass w w' p p' edge) (left j) (right i) label
      (fun x => (x.1,x.2 j)) (fun x => (x.1,x.2 i)) w w' edge := by
  have hn (z : Exposed V L P) : 0 ≤ joint w w' edge z :=
    mul_nonneg (mul_nonneg (hw _) (hw' _)) (he _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    have H := mean_of_side (mass w w' p p' edge) (left j)
      (fun z => g (right i z) * h (label z)) (joint w w' edge)
      first (fun x => (x.1,x.2 j)) (fun f z => rest p j f (first z))
      (fun z => rest p' i g (second z) * h z.2.2.2.2) hn
    simp only [mul_assoc]
    refine H ?_ ?_ (fun f z M _ => rest_mul p j f M (first z))
      (fun f _ _ _ _ eq => congrArg (rest p j f) eq)
    · intro f
      simpa only [mul_assoc] using tagged_mean w w' p p' edge i j f g h
    · intro f
      simpa only [mul_one, rest_one hs'] using
        tagged_mean w w' p p' edge i j f (fun _ => 1) (fun _ => 1)
  · intro f h
    have H := mean_of_side (mass w w' p p' edge) (right i)
      (fun z => f (left j z) * h (label z)) (joint w w' edge)
      second (fun x => (x.1,x.2 i)) (fun g z => rest p' i g (second z))
      (fun z => rest p j f (first z) * h z.2.2.2.2) hn
    simp only [mul_assoc]
    refine H ?_ ?_ (fun g z M _ => rest_mul p' i g M (second z))
      (fun g _ _ _ _ eq => congrArg (rest p' i g) eq)
    · intro g
      simpa only [mul_assoc, mul_left_comm, mul_comm] using tagged_mean w w' p p' edge i j f g h
    · intro g
      simpa only [mul_one, one_mul, rest_one hs] using
        tagged_mean w w' p p' edge i j (fun _ => 1) g (fun _ => 1)
  · intro f g h
    rw [tagged_mean w w' p p' edge i j (fun x => f (x.1,x.2 j)) (fun x => g (x.1,x.2 i)) h]
    simp only [rest_test hs, rest_test hs', Fintype.sum_prod_type (α₁ := V), first, second, joint]

end UniversalClique.CorePair
