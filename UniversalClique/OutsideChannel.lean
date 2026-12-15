module

public import UniversalClique.OutsideComparison
public import UniversalClique.MixChannel

/-!
# Randomly sampled targets, outside keys and finite observations

The target set and the outside set may both vary with a hidden index.
Given the selected triple, a common channel can generate additional
observations and discard raw inputs. The comparison uses the very same
choice of index and channel. Information cost is linear in target size.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset RelativeEntropy FiniteScore

structure OutsideChannel (k m : ℕ) (X J Y : Type) [Fintype J] [Fintype Y] where
  w : J → ℝ
  T : J → Finset (Fin k)
  B : J → Finset (Fin k)
  K : ∀ j, FiniteSetup.Triple (T j) (B j) X → Y → ℝ
  nn : ∀ j, 0 ≤ w j
  norm : ∑ j, w j = 1
  size : ∀ j, (T j).card = m
  disj : ∀ j, Disjoint (T j) (B j)
  knn : ∀ j a y, 0 ≤ K j a y
  knorm : ∀ j a, ∑ y, K j a y = 1

namespace OutsideChannel

variable {k m : ℕ} {X J Y : Type} [Fintype X] [Fintype J] [Fintype Y]
  (a : OutsideChannel k m X J Y) (v : FiniteSetup k X)

def refLaw : Y → ℝ := mix a.w a.K (fun j => v.comparison (a.T j) (a.B j))

def law (s : Bool) : Y → ℝ := mix a.w a.K (fun j => v.actual (a.T j) (a.B j) s)

theorem cost {C δ : ℝ} (hm : 2 ≤ m) (hc : 0 ≤ C)
    (ha : v.Accurate δ) (hw : v.setup.Within C) :
    (∀ s y, 0 < a.law v s y → 0 < a.refLaw v y) ∧
    kl (a.law v false) (a.refLaw v) + kl (a.law v true) (a.refLaw v) ≤
      (2 * (C + 1)) * m := by
  have h (j) := v.outside_comparison ha hw (hm.trans_eq (a.size j).symm) (a.disj j)
  constructor
  · intro s
    exact mix_dom a.w a.K _ _ a.nn a.knn (fun j => (h j).nn s)
      (fun j => (h j).ref_nn) (fun j => (h j).dom s)
  have hkl (s : Bool) := mix_kl a.w a.K (fun j => v.actual (a.T j) (a.B j) s)
    (fun j => v.comparison (a.T j) (a.B j)) a.nn a.norm a.knn a.knorm
    (fun j => (h j).nn s) (fun j => (h j).ref_nn) (fun j => (h j).dom s) (fun j => (h j).norm s)
  refine (add_le_add (hkl false) (hkl true)).trans ?_
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ j, a.w j * ((2 * (C + 1)) * m) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ((h j).cost.trans ?_) (a.nn j)
      rw [a.size]
      have hl : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [mul_le_of_le_one_left
        (show 0 ≤ C * (m : ℝ) + 1 by positivity) hl]
    _ = _ := by rw [← sum_mul, a.norm, one_mul]

end OutsideChannel

end UniversalClique
