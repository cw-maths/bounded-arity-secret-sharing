module

public import UniversalClique.MergeUpper
public import Mathlib.Data.Fintype.BigOperators

/-!
# Conditional laws for a bank of external arms

An external context t contains the outside vertices and any selection
data. Conditional on t and the tested vertex v, each coordinate has an
edge kernel e. The observed arm has marginal p independent of v, and the
opposite arm has marginal r independent of t.

The posterior is a product of conditional laws, with the original arm law
as fallback on impossible inputs. Thus it is normalized and supported on
the original bank for every observation. Integrating out the observed
column restores the original bank exactly.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.BankKernel

variable {T V F A L : Type*}
variable (e : T → V → F → A → L → ℝ) (p : T → F → A → ℝ) (r : V → F → L → ℝ)

/-- Both no-signalling identities hold at every pair of input vertices. -/
structure Valid [Fintype A] [Fintype L] : Prop where
  e_nn : ∀ t v f a x, 0 ≤ e t v f a x
  p_nn : ∀ t f a, 0 ≤ p t f a
  r_nn : ∀ v f x, 0 ≤ r v f x
  p_sum : ∀ t f, ∑ a, p t f a = 1
  r_sum : ∀ v f, ∑ x, r v f x = 1
  left : ∀ t v f a, ∑ x, e t v f a x = p t f a
  right : ∀ t v f x, ∑ a, e t v f a x = r v f x

/-- Conditional opposite arm at a single coordinate. -/
def fill (t : T) (v : V) (f : F) (a : A) (x : L) : ℝ :=
  if p t f a = 0 then r v f x else e t v f a x / p t f a

def original [Fintype F] (v : V) (x : F → L) : ℝ := ∏ f, r v f (x f)

def near [Fintype F] (t : T) (y : F → A) : ℝ := ∏ f, p t f (y f)

def posterior [Fintype F] (t : T) (y : F → A) (v : V) (x : F → L) : ℝ :=
  ∏ f, fill e p r t v f (y f) (x f)

variable {e p r} [Fintype A] [Fintype L] (h : Valid e p r)

section
include h

theorem fill_nonneg (t : T) (v : V) (f : F) (a : A) (x : L) :
    0 ≤ fill e p r t v f a x := by
  unfold fill
  split
  · exact h.r_nn v f x
  · exact div_nonneg (h.e_nn t v f a x) (h.p_nn t f a)

theorem fill_sum (t : T) (v : V) (f : F) (a : A) :
    ∑ x, fill e p r t v f a x = 1 := by
  by_cases ha : p t f a = 0
  · simp only [fill, ha, ite_true, h.r_sum]
  · simp only [fill, ite_eq_right ha, div_eq_mul_inv, ← Finset.sum_mul, h.left, mul_inv_cancel₀ ha]

/-- The conditioning identity holds also at observations of mass zero. -/
theorem condition (t : T) (v : V) (f : F) (a : A) (x : L) :
    p t f a * fill e p r t v f a x = e t v f a x := by
  unfold fill
  split
  · next ha =>
      have hle : e t v f a x ≤ ∑ z, e t v f a z :=
        Finset.single_le_sum (fun z _ => h.e_nn t v f a z) (Finset.mem_univ x)
      rw [h.left, ha] at hle
      rw [ha, zero_mul, le_antisymm hle (h.e_nn t v f a x)]
  · next ha => exact mul_div_cancel₀ _ ha

theorem fill_ac (t : T) (v : V) (f : F) (a : A) (x : L) (hx : r v f x = 0) :
    fill e p r t v f a x = 0 := by
  have hle : e t v f a x ≤ ∑ b, e t v f b x :=
    Finset.single_le_sum (fun b _ => h.e_nn t v f b x) (Finset.mem_univ a)
  rw [h.right, hx] at hle
  simp [fill, hx, le_antisymm hle (h.e_nn t v f a x)]

variable [Fintype F]

theorem original_nonneg (v : V) (x : F → L) : 0 ≤ original r v x :=
  Finset.prod_nonneg fun f _ => h.r_nn v f (x f)

theorem near_nonneg (t : T) (y : F → A) : 0 ≤ near p t y :=
  Finset.prod_nonneg fun f _ => h.p_nn t f (y f)

theorem posterior_nonneg (t : T) (y : F → A) (v : V) (x : F → L) :
    0 ≤ posterior e p r t y v x :=
  Finset.prod_nonneg fun f _ => fill_nonneg h t v f (y f) (x f)

/-- Even a column that could not have been observed gives a posterior
supported on the original bank. -/
theorem posterior_ac (t : T) (y : F → A) (v : V) (x : F → L)
    (hx : original r v x = 0) : posterior e p r t y v x = 0 := by
  obtain ⟨f, hf, hz⟩ := Finset.prod_eq_zero_iff.mp hx
  exact Finset.prod_eq_zero hf (fill_ac h t v f (y f) (x f) hz)

/-- The observation and posterior together have exactly the joint
edge-product law at fixed vertices. -/
theorem joint (t : T) (y : F → A) (v : V) (x : F → L) :
    near p t y * posterior e p r t y v x = ∏ f, e t v f (y f) (x f) := by
  simp only [near, posterior, ← Finset.prod_mul_distrib, condition h]

variable [DecidableEq F]

theorem original_sum (v : V) : ∑ x, original r v x = 1 := by
  unfold original
  rw [← Fintype.prod_sum (κ := fun _ : F => L) (r v)]
  simp [h.r_sum]

theorem near_sum (t : T) : ∑ y, near p t y = 1 := by
  unfold near
  rw [← Fintype.prod_sum (κ := fun _ : F => A) (p t)]
  simp [h.p_sum]

theorem posterior_sum (t : T) (y : F → A) (v : V) :
    ∑ x, posterior e p r t y v x = 1 := by
  unfold posterior
  rw [← Fintype.prod_sum (κ := fun _ : F => L) (fun f => fill e p r t v f (y f))]
  simp [fill_sum h]

/-- Forgetting the near arms restores the original opposite arms, jointly. -/
theorem restore (t : T) (v : V) (x : F → L) :
    ∑ y, near p t y * posterior e p r t y v x = original r v x := by
  simp only [joint h, original]
  rw [← Fintype.prod_sum (κ := fun _ : F => A) (fun f a => e t v f a (x f))]
  simp only [h.right]

end

section

variable [Fintype F] [DecidableEq F]
variable {T' V' F' A' L' : Type*} [Fintype F'] [DecidableEq F'] [Fintype A'] [Fintype L']
variable {e' : T' → V' → F' → A' → L' → ℝ} {p' : T' → F' → A' → ℝ} {r' : V' → F' → L' → ℝ}

include h in
/-- The two tested vertices can have different kernels and alphabets.
Replacing both observed columns by independent reference draws restores
the product of their original arm laws, even with the contexts fixed. -/
theorem restore_pair (h' : Valid e' p' r') (t : T) (t' : T') (v : V) (v' : V')
    (x : F → L) (x' : F' → L') :
    (∑ y : (F → A) × (F' → A'), (near p t y.1 * near p' t' y.2) *
      (posterior e p r t y.1 v x * posterior e' p' r' t' y.2 v' x')) =
      original r v x * original r' v' x' := by
  rw [Fintype.sum_prod_type, ← restore h t v x, ← restore h' t' v' x',
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y' _ => mul_mul_mul_comm _ _ _ _

end

section

open scoped Classical

variable {I : Type*} [Fintype I] [Fintype F]

/-- Supply the columns used by the discarded-history comparison directly
from an edge kernel. In the actual history, q may correlate the observed
arms. Only its support and normalization enter this construction. -/
def columns (h : Valid e p r) (w : I → ℝ) (q : I → (F → A) → ℝ)
    (t : I → T) (v : I → V)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ i y, 0 ≤ q i y) (hq1 : ∀ i, ∑ y, q i y = 1)
    (hdom : ∀ i y, 0 < q i y → 0 < near p (t i) y) :
    MergeUpper.Columns I F A L where
  w := w
  q := q
  p i := p (t i)
  r i := r (v i)
  fill i := fill e p r (t i) (v i)
  edge i := e (t i) (v i)
  w_nn := hw
  w_sum := hw1
  q_nn := hq
  q_sum := hq1
  p_nn i := h.p_nn (t i)
  p_sum i := h.p_sum (t i)
  fill_nn i := fill_nonneg h (t i) (v i)
  fill_sum i := fill_sum h (t i) (v i)
  supported := hdom
  condition i := condition h (t i) (v i)
  marginal i := h.right (t i) (v i)

end

end UniversalClique.BankKernel
