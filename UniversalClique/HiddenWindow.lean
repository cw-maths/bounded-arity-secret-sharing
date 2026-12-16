module

public import UniversalClique.HiddenTilt

/-!
# Reserving a decoder interval after stabilizing an outside weight

An energy window can contain any prescribed finite decoder search.
Its length bound depends on neither the number of replica roles nor
the size of a native mark.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy MergeUpper
open scoped Classical

theorem hidden_window (e : ℕ) (next : ℕ → ℕ) (hn : ∀ j, j < next j)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, e < N ∧ ∀ (Ω H : Type) [Fintype Ω] (p R : Ω → ℝ) (l : ℕ → Ω → H),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → (∀ z, 0 ≤ R z ∧ R z ≤ 1) →
      (∀ i, Reads (l (i+1)) (l i)) →
      ∃ j : ℕ, e ≤ j ∧ next j ≤ N ∧ ∀ k, j ≤ k → k < next j →
        Real.sqrt (energy p R (l (k+1)) - energy p R (l k)) ≤ δ := by
  obtain ⟨N,hN,H⟩ := stable_jump 1 δ hδ (fun j => next (e+j)) (fun j =>
    (Nat.le_add_left j e).trans_lt (hn _))
  refine ⟨e+N,by omega,?_⟩
  intro Ω L _ p R l hp hp1 hr hl
  let f := fun (_ : Unit) => R
  let h := fun (_ : Unit) => l
  have hb := energy_bounds p f h univ hp hp1 (fun _ _ => hr)
  have hm : Monotone (fun i => energy p R (l i)) :=
    monotone_nat_of_le_succ (energy_mono p f h hp (fun _ => hl) ())
  obtain ⟨j,hj,hs⟩ := H Unit univ (fun _ i => energy p R (l (e+i))) (by simp)
    (fun a ha i => hb a ha (e+i)) (fun _ _ => hm.comp (monotone_const.add monotone_id))
  refine ⟨e+j,by omega,by omega,fun k he hk => ?_⟩
  refine (Real.sqrt_le_sqrt (sub_le_sub (hm ?_) (hm he))).trans (hs () (mem_univ ()))
  change k+1 ≤ e + next (e+j)
  omega

theorem marginal_l1 {Ω H : Type} [Fintype Ω] [Fintype H] (p q : Ω → ℝ) (h : Ω → H)
    (ε : ℝ) (he : (∑ z, |p z - q z|) ≤ ε) :
    tv (marginal p h) (marginal q h) ≤ ε / 2 :=
  (ArmRepair.contract p q h).trans (div_le_div_of_nonneg_right he (by norm_num))

/-- Expose a bounded density on a common base. The conclusion holds
on the full retained output, even if the hidden factor is not itself
approximable by any function of that base. -/
theorem project_weight {I W X Y H V : Type} [Fintype I] [DecidableEq I]
    [Fintype W] [Fintype X] [Fintype V] {D e : ℕ}
    (r : W → ℝ) (p : W → I → X → ℝ) (f : Bool → W → (I → Option X) → Y)
    (S : Finset I) (R A q : Space I W X D → ℝ)
    (h : Space I W X D → H) (v : Space I W X D → V) (k : Fin D)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∑ w, r w = 1)
    (hp : ∀ w i a, 0 ≤ p w i a) (hp1 : ∀ w i, ∑ a, p w i a = 1)
    (he : e ≤ k.val) (hR : VisibleInput S e R)
    (ha : Reads h A) (hl : Reads h (block (read f) S k.val))
    (hh : Reads (block (read f) univ k.val) h)
    (hv : Reads (block (read f) univ k.val) v)
    {C ε δ : ℝ} (hb : ∀ z, |A z| ≤ C) (hc : 0 ≤ C) (hu : ∀ z, 0 ≤ R z ∧ R z ≤ 1)
    (hq : (∑ z, |q z - product r p z * (A z * R z)|) ≤ ε)
    (hen : Real.sqrt (energy (product r p) R (block (read f) S (k.val+1)) -
      energy (product r p) R (block (read f) S k.val)) ≤ δ) :
    ∃ w : Space I W X D → ℝ, Reads h w ∧ (∀ z, |w z| ≤ C) ∧
      tv (marginal q v) (marginal (fun z => product r p z * w z) v) ≤
        ε / 2 + C * δ / 2 := by
  let l := block (read (D := D) f) S k.val
  let u := product (D := D) r p
  refine ⟨fun z => A z * pred u R l z,?_,?_,?_⟩
  · intro z z' hz
    exact congrArg₂ (· * ·) (ha _ _ hz) (reads_pred _ _ _ _ _ (hl _ _ hz))
  · intro z
    have hpred := pred_bounds u R l (product_nn _ _ hr hp) hu z
    rw [abs_mul,abs_of_nonneg hpred.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hpred.2).trans (hb z)
  refine (ArmRepair.triangle _ _ _).trans (add_le_add (marginal_l1 _ _ v _ hq) ?_)
  exact (hidden_tilt r p f S R A v k hr hr1 hp hp1 he hR
    (fun x y hxy => ha x y (hh x y hxy)) hv hb hc).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hen hc) (by norm_num))

end UniversalClique.Replica
