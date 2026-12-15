module

public import UniversalClique.GridFactor
public import UniversalClique.LocalProducts
public import UniversalClique.RevealMark

/-!
# Local kernels after disclosure of the public pair mark

Choose a single kernel before choosing which of the other records
to retain. In the arm application, the local input can contain the
full vertex at one endpoint and the public projection at the other.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore RelativeEntropy ArmRepair Finset
open scoped Classical

variable {R d q : ℕ} {Ω Y X U B : Type} [Fintype Ω] [Fintype X] [Nonempty X] [Fintype B]
  {p : Ω → ℝ} {m : Marks 1 R Ω Y} {φ : Y → X} {ε : ℝ}

omit [Fintype B] in
theorem Projected.local_law (h : Projected p m φ d q ε) (hp : ∀ z, 0 ≤ p z)
    (s : Ω → U) (hs : Reads s (view m 0 0 d)) :
    ∃ k : U → X → ℝ, (∀ t a, 0 ≤ k t a) ∧ (∀ t, ∑ a, k t a = 1) ∧
      ∀ (H : Type) [Fintype H] (r : Ω → H) (l : H → U),
        Reads (records m (d+q)) r → (∀ z, l (r z) = s z) →
        err p (φ ∘ edge m 0 0) r (k ∘ l) ≤ ε := by
  let x := φ ∘ edge m 0 0
  obtain ⟨k,hk,hn,hn1⟩ := local_completion p hp x (view m 0 0 d) s hs
  refine ⟨k,hn,hn1,?_⟩
  intro H _ r l hr hl
  refine le_trans (le_of_eq ?_) (h H r hr)
  unfold err
  congr 1
  funext w
  rw [ArmRepair.attach,marginal,marginal,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : r z = w.2
  · rw [ite_eq_left hz,ite_eq_left hz,← hz,Function.comp_apply,hl]
    rcases (hp z).eq_or_lt with he|he
    · simp [← he]
    rw [hk z he]
  simp only [ite_eq_right hz,zero_mul]

theorem Projected.after_reveal (h : Projected p m φ d q ε) (hp : ∀ z, 0 ≤ p z)
    (s : Ω → U) (hs : Reads s (view m 0 0 d)) (g : X → B) :
    ∃ k : B → U → X → ℝ, (∀ b t a, 0 ≤ k b t a) ∧ (∀ b t, ∑ a, k b t a = 1) ∧
      ∀ (H : Type) [Fintype H] (r : Ω → H) (l : H → U),
        Reads (records m (d+q)) r → (∀ z, l (r z) = s z) →
        err p (φ ∘ edge m 0 0) (fun z => (g (φ (edge m 0 0 z)),r z))
          (fun t => k t.1 (l t.2)) ≤ 2 * ε := by
  obtain ⟨k,hn,hn1,he⟩ := h.local_law hp s hs
  refine ⟨fun b u => update (k u) g b,fun b u => update_nn _ g (hn u) b,
    fun b u => update_sum _ g (hn1 u) b,?_⟩
  intro H _ r l hr hl
  exact (reveal_error p (φ ∘ edge m 0 0) r (k ∘ l) g (fun t => hn _) (fun t => hn1 _)).trans
    (mul_le_mul_of_nonneg_left (he H r l hr hl) (by norm_num))

end UniversalClique.Grid
