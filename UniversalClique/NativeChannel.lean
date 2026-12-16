module

public import UniversalClique.NativeOutside
public import UniversalClique.NativeExtension
public import UniversalClique.NativeMix
public import UniversalClique.OutsideChannel

/-!
# The native marginal of a common outside channel

The output still contains the message. Forgetting that one coordinate
gives exactly the law to which the sampled array estimate applies.
The two injections are included in this intermediate output for use in
forming the observations. Neither injection is announced publicly.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy
open scoped Classical

abbrev Experiment (k t R : ℕ) (X P E : Type) :=
  Sample (AssignmentKeys P E k × KeyDraw k t X) P R

variable {k n d D R : ℕ} {P E X : Type}
  [Fintype X] [Fintype P] [DecidableEq P] [Fintype E]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (hf : Placed d f) (l : ℕ)

def channel : OutsideChannel k n X (Selection P E k R) (Experiment k t R X P E × X) where
  w _ := (Fintype.card (Selection P E k R) : ℝ)⁻¹
  T := selected f
  B := outsiders hd f l
  K := attachIndex fun j => v.extend p t (selected f j) (outsiders hd f l j)
  nn _ := by positivity
  norm := by
    have hn := selection_nonempty hP hk
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  size j := clique_card j.1 f j.2
  disj j := selected_disjoint hd f l j hf
  knn := attachIndex_nn _ (fun _ => v.extend_nn p t _ _ hp)
  knorm := attachIndex_sum _ (fun _ => v.extend_sum p t _ _ hp)

theorem channel_ref :
    marginal ((channel v p t hp hP hk hd f hf l).refLaw v) Prod.fst =
      uniform 1 R P (FiniteScore.tagged (E := AssignmentKeys P E k) (v.probed p t)) :=
  mix_native (fun j => v.comparison (selected f j) (outsiders hd f l j))
    (fun j => v.extend p t (selected f j) (outsiders hd f l j)) _
    (fun _ => v.extend_ref p t _ _ hp)

theorem channel_actual {δ : ℝ} (ha : v.Accurate δ) (s : Bool) :
    marginal ((channel v p t hp hP hk hd f hf l).law v s) Prod.fst =
      uniform 1 R P (FiniteScore.tagged (E := AssignmentKeys P E k) (v.probed p t)) :=
  mix_native (fun j => v.actual (selected f j) (outsiders hd f l j) s)
    (fun j => v.extend p t (selected f j) (outsiders hd f l j)) _
    (fun _ => v.extend_actual p t _ _ hp ha s)

end UniversalClique.Native
