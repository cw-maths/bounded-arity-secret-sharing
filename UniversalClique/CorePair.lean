module

public import UniversalClique.ArmProduct
public import UniversalClique.Pool

/-!
# Coupling two core site records from the edge kernel

Draw the two vertices independently. Draw their shared edge, including its
pair-only label, conditionally on both vertices. At each site draw a full
array of independent arms and replace the shared coordinate by the one
on the edge. The unused random draws make the pair alphabet independent
of which pair was chosen.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.CorePair

open ArmProduct

/-- Two vertices, a shared edge and the two arrays before replacement. -/
abbrev Record (V I L P : Type) := V × V × (L × L × P) × (I → L) × (I → L)

private abbrev Draw (V L P : Type) := V × V × (L × L × P)

variable {V I L P : Type}

private def near (z : Draw V L P) : V × L := (z.1, z.2.2.1)
private def far (z : Draw V L P) : V × L := (z.2.1, z.2.2.2.1)

private def law (w w' : V → ℝ) (edge : V → V → L × L × P → ℝ)
    (z : Draw V L P) : ℝ := w z.1 * w' z.2.1 * edge z.1 z.2.1 z.2.2

variable [Fintype I]

def mass (w w' : V → ℝ) (p p' : V → I → L → ℝ) (edge : V → V → L × L × P → ℝ)
    (z : Record V I L P) : ℝ :=
  w z.1 * w' z.2.1 * edge z.1 z.2.1 z.2.2.1 *
    (∏ i, p z.1 i (z.2.2.2.1 i)) * (∏ i, p' z.2.1 i (z.2.2.2.2 i))

variable [DecidableEq I]

def left (j : I) (z : Record V I L P) : V × (I → L) :=
  (z.1, Function.update z.2.2.2.1 j z.2.2.1.1)

def right (i : I) (z : Record V I L P) : V × (I → L) :=
  (z.2.1, Function.update z.2.2.2.2 i z.2.2.1.2.1)

variable [Fintype L]

/-- Average over all other arms given one vertex and its shared arm. -/
private def fill (p : V → I → L → ℝ) (i : I) (f : V × (I → L) → ℝ) (t : V × L) : ℝ :=
  ∑ y : I → L, (∏ k, p t.1 k (y k)) * f (t.1, Function.update y i t.2)

variable {p p' : V → I → L → ℝ}

private theorem fill_mul (p : V → I → L → ℝ) (i : I)
    (f : V × (I → L) → ℝ) (g : V × L → ℝ) (t : V × L) :
    fill p i (fun x => f x * g (x.1, x.2 i)) t = fill p i f t * g t := by
  simp only [fill, Function.update_self, Finset.sum_mul, mul_assoc, Prod.mk.eta]

private theorem fill_vertex (hs : ∀ v i, ∑ a, p v i a = 1) (i : I) (f : V → ℝ) (t : V × L) :
    fill p i (fun x => f x.1) t = f t.1 := by
  simp only [fill, ← Finset.sum_mul, ArmProduct.prod_sum hs, one_mul]

private theorem fill_one (hs : ∀ v i, ∑ a, p v i a = 1) (i : I) (t : V × L) :
    fill p i (fun _ => 1) t = 1 := fill_vertex hs i (fun _ => 1) t

variable [Fintype V] [Fintype P]
variable {w w' : V → ℝ} {edge : V → V → L × L × P → ℝ}

/-- Regroup the draws into the two conditionally independent fillings.
The shared edge itself has an arbitrary joint distribution. -/
private theorem pair_mean (w w' : V → ℝ) (p p' : V → I → L → ℝ)
    (edge : V → V → L × L × P → ℝ) (i j : I) (f g : V × (I → L) → ℝ) :
    (∑ z, mass w w' p p' edge z * (f (left j z) * g (right i z))) =
    ∑ z, law w w' edge z * (fill p j f (near z) * fill p' i g (far z)) := by
  simp only [Fintype.sum_prod_type, mass, left, right, law, fill, near, far,
    Finset.sum_mul, Finset.mul_sum]
  iterate 5 apply Finset.sum_congr rfl; intro _ _
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

private theorem one_vertex (w : V → ℝ) (hs : ∀ v i, ∑ a, p v i a = 1) (f : V → ℝ) :
    (∑ x, site w p x * f x.1) = ∑ v, w v * f v := by
  simp only [Fintype.sum_prod_type, site, ← Finset.sum_mul, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Fintype.prod_sum (κ := fun _ : I => L) (p v)]
  simp [hs]

private theorem indep_left (w w' : V → ℝ) (i : I)
    (hs' : ∀ v i, ∑ a, p' v i a = 1)
    (hr : ∀ v u (g : L → ℝ), (∑ e, edge v u e * g e.2.1) = ∑ a, p' u i a * g a)
    (f : V → ℝ) (g : V × (I → L) → ℝ) :
    (∑ z, law w w' edge z * (f (near z).1 * fill p' i g (far z))) =
      (∑ v, w v * f v) * ∑ y, site w' p' y * g y := by
  rw [resample w' hs' i g, Finset.sum_mul]
  simp only [Fintype.sum_prod_type (α₁ := V), law, near, far]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have he := hr v u (fun a => fill p' i g (u, a))
  refine Eq.trans ?_ (congrArg (fun c => w v * f v * (w' u * c)) he)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem indep_right (w w' : V → ℝ) (j : I)
    (hs : ∀ v i, ∑ a, p v i a = 1)
    (hl : ∀ v u (g : L → ℝ), (∑ e, edge v u e * g e.1) = ∑ a, p v j a * g a)
    (f : V × (I → L) → ℝ) (g : V → ℝ) :
    (∑ z, law w w' edge z * (fill p j f (near z) * g (far z).1)) =
      (∑ x, site w p x * f x) * ∑ u, w' u * g u := by
  rw [resample w hs j f, Finset.sum_mul]
  simp only [Fintype.sum_prod_type (α₁ := V), law, near, far]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum (s := Finset.univ) (f := fun u => w' u * g u)]
  apply Finset.sum_congr rfl
  intro u _
  have he := hl v u (fun a => fill p j f (v, a))
  refine Eq.trans ?_ (congrArg (fun c => w v * c * (w' u * g u)) he)
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring


/-- Construct the pair coupling from the two marginal identities of
the no-signalling edge kernel. These identities hold for each pair of
vertices. The two shared arms need not be conditionally independent. -/
theorem coupling (i j : I)
    (hw : ∀ v, 0 ≤ w v) (hw' : ∀ v, 0 ≤ w' v)
    (hw1 : ∑ v, w v = 1) (hw1' : ∑ v, w' v = 1)
    (hp : ∀ v i a, 0 ≤ p v i a) (hp' : ∀ v i a, 0 ≤ p' v i a)
    (hs : ∀ v i, ∑ a, p v i a = 1) (hs' : ∀ v i, ∑ a, p' v i a = 1)
    (he : ∀ v u e, 0 ≤ edge v u e)
    (hl : ∀ v u (g : L → ℝ), (∑ e, edge v u e * g e.1) = ∑ a, p v j a * g a)
    (hr : ∀ v u (g : L → ℝ), (∑ e, edge v u e * g e.2.1) = ∑ a, p' u i a * g a) :
    PairLaw.Coupling (site w p) (site w' p') Prod.fst Prod.fst
      (fun x => x.2 j) (fun x => x.2 i) (mass w w' p p' edge) (left j) (right i) := by
  have hn (z : Draw V L P) : 0 ≤ law w w' edge z :=
    mul_nonneg (mul_nonneg (hw _) (hw' _)) (he _ _ _)
  have hleft (f : V × (I → L) → ℝ) :
      (∑ z, law w w' edge z * fill p j f (near z)) = ∑ x, site w p x * f x := by
    simpa only [mul_one, hw1'] using indep_right w w' j hs hl f (fun _ => 1)
  have hright (g : V × (I → L) → ℝ) :
      (∑ z, law w w' edge z * fill p' i g (far z)) = ∑ x, site w' p' x * g x := by
    simpa only [one_mul, mul_one, hw1] using indep_left w w' i hs' hr (fun _ => 1) g
  constructor
  · intro z
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw' _)) (he _ _ _))
      (Finset.prod_nonneg fun _ _ => hp _ _ _)) (Finset.prod_nonneg fun _ _ => hp' _ _ _)
  · intro f
    refine Eq.trans ?_ (hleft f)
    simpa only [fill_one hs', mul_one] using pair_mean w w' p p' edge i j f (fun _ => 1)
  · intro g
    refine Eq.trans ?_ (hright g)
    simpa only [fill_one hs, one_mul] using pair_mean w w' p p' edge i j (fun _ => 1) g
  · intro g
    let m := Pool.mean (law w w' edge) (fun z => fill p' i g (far z)) near
    refine ⟨m, fun f => ?_⟩
    rw [pair_mean, ← hleft (fun x => f x * m (x.1, x.2 j))]
    simp only [fill_mul]
    simpa only [m, mul_comm] using
      Pool.isMean hn (fun z => fill p' i g (far z)) near (fill p j f)
  · intro f
    let m := Pool.mean (law w w' edge) (fun z => fill p j f (near z)) far
    refine ⟨m, fun g => ?_⟩
    rw [pair_mean, ← hright (fun x => g x * m (x.1, x.2 i))]
    simp only [fill_mul]
    simpa only [m, mul_comm] using
      Pool.isMean hn (fun z => fill p j f (near z)) far (fill p' i g)
  · intro f g
    let G := fun x : V × (I → L) => g (x.1, x.2 i)
    rw [pair_mean w w' p p' edge i j (fun x => f x.1) G, one_vertex w hs f]
    simp only [fill_vertex hs]
    exact indep_left w w' i hs' hr f G
  · intro f g
    let F := fun x : V × (I → L) => f (x.1, x.2 j)
    rw [pair_mean w w' p p' edge i j F (fun x => g x.1), one_vertex w' hs' g]
    simp only [fill_vertex hs']
    exact indep_right w w' j hs hl F g

end UniversalClique.CorePair
