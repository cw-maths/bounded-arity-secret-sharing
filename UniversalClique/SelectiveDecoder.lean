module

public import UniversalClique.SelectiveKernel
public import UniversalClique.RevealMark
public import UniversalClique.ArrayLaw
public import UniversalClique.DecoderDrift

/-!
# Forgetting extra site histories in a two-stage decoder

Fix the fine base observation. First repair the site outputs, keeping
the original fine histories temporarily. Compare the pair kernels
given the old and new histories. After repairing pair outputs, discard
the old histories. Neither the bound nor the choice of threshold charges
the number of discarded bits or the mass of the flagged inputs.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Selective

open Finset hiding attach
open MergeUpper RelativeEntropy FiniteScore ArmRepair
open scoped Classical

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def twoStage (K : X → Y → ℝ) (L : X → Y → A → B → ℝ)
    (z : A × X) (w : B × Y) := K z.2 w.2 * L z.2 w.2 z.1 w.1

omit [Fintype X] [Fintype A] in
theorem twoStage_law (K : X → Y → ℝ) (L : X → Y → A → B → ℝ)
    (hK : ∀ x, Law (K x)) (hL : ∀ x y a, Law (L x y a)) (z : A × X) :
    Law (twoStage K L z) := by
  refine ⟨fun w => mul_nonneg ((hK _).nn _) ((hL _ _ _).nn _),?_⟩
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [twoStage,← mul_sum,(hL _ _ _).norm,mul_one,(hK _).norm]

private theorem twoStage_tv (p : X → ℝ) (q : Y → ℝ) (P : X → A → ℝ) (Q : Y → B → ℝ)
    (K : X → Y → ℝ) (L : X → Y → A → B → ℝ) (α β : ℝ)
    (hp : Law p) (hQ : ∀ y, Law (Q y)) (hK : ∀ x, Law (K x))
    (hα : tv (push K p) q ≤ α)
    (hβ : ∀ x y, tv (push (L x y) (P x)) (Q y) ≤ β) :
    tv (push (twoStage K L) (attach p P)) (attach q Q) ≤ α + β := by
  let w := attach p K
  let F (z : Y × X) := push (L z.2 z.1) (P z.2)
  let G (z : Y × X) := Q z.1
  let forget (z : B × Y × X) := (z.1,z.2.1)
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hp.nn _) ((hK _).nn _)
  have hw1 : ∑ z, w z = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [w,attach,← mul_sum,(hK _).norm,mul_one,hp.norm]
  have proj (H : Y × X → B → ℝ) (b : B) (y : Y) :
      marginal (attach w H) forget (b,y) = ∑ x, w (y,x) * H (y,x) b := by
    rw [marginal,Fintype.sum_prod_type,sum_eq_single b]
    · rw [Fintype.sum_prod_type,sum_eq_single y]
      · simp [forget,attach]
      · intro y' _ hy
        simp [forget,hy]
      simp
    · intro b' _ hb
      simp [forget,hb]
    simp
  have hf : marginal (attach w F) forget = push (twoStage K L) (attach p P) := by
    funext z
    rcases z with ⟨b,y⟩
    rw [proj,push,Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [w,attach,F,push,twoStage,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hg : marginal (attach w G) forget = attach (push K p) Q := by
    funext z
    rcases z with ⟨b,y⟩
    rw [proj]
    simp only [w,attach,G,push,sum_mul]
  rw [add_comm]
  refine (triangle _ (attach (push K p) Q) _).trans (add_le_add ?_ ?_)
  · rw [← hf,← hg]
    refine (contract _ _ _).trans ?_
    rw [attach_tv _ hw]
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hβ z.2 z.1) (hw z)).trans_eq ?_
    rw [← sum_mul,hw1,one_mul]
  rw [attach_change _ _ _ (fun y => (hQ y).nn) (fun y => (hQ y).norm)]
  exact hα

variable {I J : Type} [Fintype I] [Fintype J]
  (p : I → X → ℝ) (q : I → Y → ℝ) (f : I → X → Y)
  (P : (I → X) → J → A → ℝ) (Q : (I → Y) → J → A → ℝ)
  (τ : ℝ) (force : (I → X) → (I → Y) → J → Prop)

/-- A forced redraw may depend on the parent histories, never on the
pair answers being redrawn. For example, force every affected pair
when an endpoint's site predictor was flagged. -/
def repair :=
  twoStage (layer p q f τ (fun _ => False))
    (fun x y => layer (P x) (Q y) (fun _ => id) τ (force x y))

theorem repair_law (hq : ∀ i, Law (q i)) (hQ : ∀ y j, Law (Q y j))
    (z : (J → A) × (I → X)) : Law (repair p q f P Q τ force z) :=
  twoStage_law _ _ (layer_law _ _ _ _ _ hq)
    (fun _ y => layer_law _ _ _ _ _ (hQ y)) z

/-- The input law may have an arbitrary joint approximation error.
Each index adds at most the threshold, regardless of the fine alphabet. -/
theorem repair_tv (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i))
    (hP : ∀ x j, Law (P x j)) (hQ : ∀ y j, Law (Q y j)) (hτ : 0 ≤ τ)
    (μ : (J → A) × (I → X) → ℝ) :
    tv (push (repair p q f P Q τ force) μ)
      (attach (independent q) (fun y => independent (Q y))) ≤
    tv μ (attach (independent p) (fun x => independent (P x))) +
      (Fintype.card I + Fintype.card J : ℝ) * τ := by
  let K := repair p q f P Q τ force
  let ν := attach (independent p) (fun x => independent (P x))
  have hk : ∀ z, Law (K z) := repair_law p q f P Q τ force hq hQ
  refine (triangle _ (push K ν) _).trans (add_le_add ?_ ?_)
  · have he (r : (J → A) × (I → X) → ℝ) : push K r = marginal (attach r K) Prod.fst := by
      funext z
      simp [push,marginal,attach,Fintype.sum_prod_type]
    change tv (push K μ) (push K ν) ≤ tv μ ν
    rw [he,he]
    refine (contract _ _ _).trans_eq ?_
    exact attach_change _ _ _ (fun z => (hk z).nn) (fun z => (hk z).norm)
  rw [add_mul]
  exact twoStage_tv (independent p) (independent q)
    (fun x => independent (P x)) (fun y => independent (Q y))
    (layer p q f τ (fun _ => False))
    (fun x y => layer (P x) (Q y) (fun _ => id) τ (force x y)) _ _
    (independent_law p hp) (fun y => independent_law _ (hQ y))
    (layer_law _ _ _ _ _ hq) (layer_tv _ _ _ _ _ hp hq hτ)
    (fun x y => layer_tv _ _ _ _ _ (hP x) (hQ y) hτ)

omit [Fintype I] [Fintype J] in
private theorem marginal_self (r : A → ℝ) : marginal r id = r := by
  funext a
  simp [marginal]

/-- With no forced redraw, if neither family is flagged, every
positive output keeps all answers and truncates the site histories.
No independence is assumed for the actual input. -/
theorem repair_keeps (a : J → A) (x : I → X)
    (hs : ∀ i, tv (marginal (p i) (f i)) (q i) ≤ τ)
    (he : ∀ j, tv (P x j) (Q (fun i => f i (x i)) j) ≤ τ)
    (b : J → A) (y : I → Y)
    (hw : 0 < repair p q f P Q τ (fun _ _ _ => False) (a,x) (b,y)) :
    b = a ∧ y = fun i => f i (x i) := by
  have hy : y = fun i => f i (x i) := by
    funext i
    by_contra hn
    have hz : layer p q f τ (fun _ => False) x y = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [redraw,not_lt.mpr (hs i),Ne.symm hn]
    change 0 < layer p q f τ (fun _ => False) x y * _ at hw
    rw [hz,zero_mul] at hw
    exact (lt_irrefl _ hw)
  refine ⟨?_,hy⟩
  subst y
  funext j
  by_contra hn
  have hz : layer (P x) (Q (fun i => f i (x i))) (fun _ => id) τ (fun _ => False)
      a b = 0 := by
    apply prod_eq_zero (mem_univ j)
    simp [redraw,marginal_self,not_lt.mpr (he j),Ne.symm hn]
  unfold repair twoStage at hw
  simp only [hz,mul_zero] at hw
  exact lt_irrefl _ hw

/-- The repaired singleton depends only on its own input and predictors,
even with coupled old histories and arbitrary pair flags. -/
theorem repair_site_test (hq : ∀ i, Law (q i)) (hQ : ∀ y j, Law (Q y j))
    (a : J → A) (x : I → X) (i : I) (g : Y → ℝ) :
    (∑ w, repair p q f P Q τ force (a,x) w * g (w.2 i)) =
      ∑ t, redraw (p i) (q i) (f i) τ False (x i) t * g t := by
  let r i := redraw (p i) (q i) (f i) τ False (x i)
  have hr (i) : Law (r i) := redraw_law _ _ _ _ _ (hq i) _
  have eq (y : I → Y) :
      ∑ b, repair p q f P Q τ force (a,x) (b,y) * g (y i) = independent r y * g (y i) := by
    rw [← sum_mul]
    change (∑ b, independent r y *
      layer (P x) (Q y) (fun _ => id) τ (force x y) a b) * _ = _
    rw [← mul_sum,(layer_law _ _ _ _ _ (hQ y) a).norm,mul_one]
  rw [Fintype.sum_prod_type,sum_comm]
  refine (sum_congr rfl fun y _ => eq y).trans ?_
  have hs := ArrayModel.resample r (fun i => (hr i).norm) i (fun y => g (y i))
  simp only [Function.update_self,← sum_mul] at hs
  rw [show (∑ y, independent r y * g (y i)) = _ from hs,
    show ∑ y : I → Y, ∏ j, r j (y j) = 1 from (independent_law r hr).norm,one_mul]

end UniversalClique.Selective

namespace UniversalClique.FiniteScore

open Finset RelativeEntropy
open scoped Classical

/-- In particular a fine site kernel, truncated to the frozen prefix,
is a version for that prefix under the same conditioning observation. -/
theorem Version.map {Ω H X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]
    {p : Ω → ℝ} {x : Ω → X} {h : Ω → H} {G : H → X → ℝ} (v : Version p x h G)
    (f : X → Y) : Version p (f ∘ x) h (fun b => marginal (G b) f) := by
  refine ⟨?_,fun b => marginal_nonneg (v.nn b) f,fun b => (ArmRepair.total _ _).trans (v.norm b)⟩
  intro z hz
  funext y
  rw [v.agrees z hz]
  have he := marginal_sum (kernel p x h z) f (fun t => if t = y then (1 : ℝ) else 0)
  refine Eq.trans (b := ∑ a, kernel p x h z a * (if f a = y then (1 : ℝ) else 0))
    (by simpa [mul_ite] using he) ?_
  simp only [kernel,pred,Pool.mean,marginal,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (x w)]
  · by_cases hh : h w = h z <;> by_cases hy : f (x w) = y <;> simp [hh,hy,atom]
  · intro a _ ha
    simp [atom,Ne.symm ha]
  simp

end UniversalClique.FiniteScore
