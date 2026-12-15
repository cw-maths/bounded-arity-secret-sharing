module

public import UniversalClique.GridExchange
public import UniversalClique.PredictionSymmetry

/-!
# Projected records and relabeling of the two endpoint families

The projected record contains the base and the two projected sides.
Live relabelings transport the partition into observation fibres.
The exchanges fix this observation and make every other tested edge
and its previous observation visible at the next layer.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore
open scoped Classical

abbrev Marks (n D : ℕ) (Ω Y : Type) := Support n D → Support n D → Ω → Y

variable {n D : ℕ} {Ω Y : Type}

def view (m : Marks n D Ω Y) (i j : Fin n) (d : ℕ) (z : Ω) (S T : Support n D) : Option Y :=
  if Visible i j d S T then some (m S T z) else none

def edge (m : Marks n D Ω Y) (i j : Fin n) := m (point D i) (point D j)

def Exchangeable (p : Ω → ℝ) (m : Marks n D Ω Y) : Prop :=
  ∀ π τ : Equiv.Perm (Index n D), ∃ σ : Equiv.Perm Ω, (∀ z, p (σ z) = p z) ∧
    ∀ S T z, m S T (σ z) = m (rename π S) (rename τ T) z

variable (m : Marks n D Ω Y)

theorem view_eq {i j : Fin n} {d : ℕ} {x y : Ω} :
    view m i j d x = view m i j d y ↔
      ∀ S T, Visible i j d S T → m S T x = m S T y := by
  constructor
  · intro h S T hv
    simpa only [view, ite_eq_left hv, Option.some.injEq] using congrFun (congrFun h S) T
  intro h
  funext S T
  by_cases hv : Visible i j d S T
  · simp only [view, ite_eq_left hv, h S T hv]
  · simp only [view, ite_eq_right hv]

theorem view_mono (i j : Fin n) {d e : ℕ} (h : d ≤ e) :
    Reads (view m i j e) (view m i j d) := by
  intro x y he
  exact (view_eq m).mpr fun S T hv => (view_eq m).mp he S T (visible_mono h hv)

theorem view_perm (π τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm Ω)
    (hm : ∀ S T z, m S T (σ z) = m (rename (permute D π) S) (rename (permute D τ) T) z)
    (i j : Fin n) (d : ℕ) (x y : Ω) :
    view m i j d (σ x) = view m i j d (σ y) ↔ view m (π i) (τ j) d x = view m (π i) (τ j) d y := by
  rw [view_eq, view_eq]
  constructor
  · intro he S T hv
    have hv' := perm_visible π.symm τ.symm hv
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hv'
    have h := he _ _ hv'
    have hs := rename_inverse π.symm S
    have ht := rename_inverse τ.symm T
    rw [Equiv.symm_symm] at hs ht
    rwa [hm,hm,hs,ht] at h
  intro he S T hv
  rw [hm,hm]
  exact he _ _ (perm_visible π τ hv)

theorem view_swap (i j : Fin n) (d : Fin D) (σ : Equiv.Perm Ω)
    (hm : ∀ S T z, m S T (σ z) = m (rename (exchange i d) S) (rename (exchange j d) T) z) :
    (∀ z, edge m i j (σ z) = edge m i j z) ∧
    (∀ z, view m i j d.val (σ z) = view m i j d.val z) ∧
    ∀ a b, i ≠ a ∨ j ≠ b →
      Reads (view m i j (d.val+1)) (edge m a b ∘ σ) ∧
      Reads (view m i j (d.val+1)) (view m a b d.val ∘ σ) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [edge,hm,fix_point,fix_point]
  · intro z
    apply (view_eq m).mpr
    intro S T hv
    obtain ⟨hs,ht⟩ := fix_visible d hv
    rw [hm,hs,ht]
  intro a b hne
  constructor
  · intro x y hxy
    simp only [Function.comp_apply,edge,hm]
    exact (view_eq m).mp hxy _ _ (expose_point i j d hne)
  intro x y hxy
  apply (view_eq m).mpr
  intro S T hv
  rw [hm,hm]
  exact (view_eq m).mp hxy _ _ (expose i j d hv)

end UniversalClique.Grid
