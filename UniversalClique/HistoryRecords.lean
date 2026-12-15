module

public import UniversalClique.ArmBudget
public import UniversalClique.HistoryChoice
public import UniversalClique.HistoryChain
public import UniversalClique.Clipping

/-!
# Simultaneous information estimates for histories and their increments

Section 1, equation (3). All three costs are computed from the same
two branch distributions and the same reference. Histories are specified
by the information they contain. The inputs concerning the reference law
are a block product inequality, conditional independence of unexposed arms
and separate conditional fillings. No divergence profiles are inputs.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain

open RelativeEntropy HistoryChoice Finset Prefix
open scoped Classical

/-- Record maps on a common probability space. The pair observation
adds two increments and the one extra label between them. -/
structure Records (m : ℕ) (Ω H W V A L : Type) where
  hist : Finset (Fin m) → Ω → H
  inc : Finset (Fin m) → Fin m → Ω → W
  vertex : Finset (Fin m) → Fin m → W → V
  arm : Finset (Fin m) → Fin m → Fin m → W → A
  label : Finset (Fin m) → Fin m → Fin m → Ω → L

namespace Records

variable {m : ℕ} {Ω H W V A L : Type}
  (r : Records m Ω H W V A L) (q p : Ω → ℝ)

def joint (S : Finset (Fin m)) (i j : Fin m) (ω : Ω) : W × W × L :=
  (r.inc S i ω, r.inc S j ω, r.label S i j ω)

def left (S : Finset (Fin m)) (i j : Fin m) : Endpoint (W × W × L) W V A :=
  ⟨Prod.fst, r.vertex S i, r.arm S i j⟩

def right (S : Finset (Fin m)) (i j : Fin m) : Endpoint (W × W × L) W V A :=
  ⟨fun z => z.2.1, r.vertex S j, r.arm S j i⟩

variable [Fintype Ω] [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L]

def one (S : Finset (Fin m)) (i : Fin m) (a : H) : W → ℝ :=
  given q (r.hist S) (r.inc S i) a

def two (S : Finset (Fin m)) (i j : Fin m) (a : H) : W × W × L → ℝ :=
  given q (r.hist S) (r.joint S i j) a

def u : Cost m := fun S i j =>
  ∑ a, marginal q (r.hist S) a * (Endpoint.mk id (r.vertex S i) (r.arm S i j)).armCost
    (r.one q S i a) (r.one p S i a)

def pair : Cost m := fun S i j =>
  ∑ a, marginal q (r.hist S) a * kl (r.two q S i j a)
    (comparison (r.left S i j) (r.right S i j) (r.two q S i j a) (r.two p S i j a))

/-- Properties of the record maps and the reference law. The histories
of size one or two larger encode exactly the indicated new records. -/
structure Reference : Prop where
  empty : ∃ a, ∀ ω, r.hist ∅ ω = a
  single : ∀ S i, i ∉ S → ∀ ω ω', r.hist (insert i S) ω = r.hist (insert i S) ω' ↔
    r.hist S ω = r.hist S ω' ∧ r.inc S i ω = r.inc S i ω'
  double : ∀ S i j, i ∉ S → j ∉ S → i ≠ j → ∀ ω ω',
    r.hist (insert i (insert j S)) ω = r.hist (insert i (insert j S)) ω' ↔
      r.hist S ω = r.hist S ω' ∧ r.joint S i j ω = r.joint S i j ω'
  blocks : ∀ k, 0 < k → 2 * k ≤ m → ∀ B : Fin (m / k) → Finset (Fin m),
    (∀ i, (B i).card = k) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    ProductBound p (fun i => r.hist (B i)) 2
  arms : ∀ S i, i ∉ S → ∀ a, 0 < marginal p (r.hist S) a →
    ArmsGivenVertex (r.one p S i a) (r.vertex S i)
      (fun j : ↥(insert i S)ᶜ => r.arm S i j)
  fillings : ∀ S i j, i ∉ S → j ∉ S → i ≠ j → ∀ a, 0 < marginal p (r.hist S) a →
    SeparateFillings (r.left S i j) (r.right S i j) (r.two p S i j a)

variable {r q p}
variable (ref : r.Reference p) (hq : ∀ ω, 0 ≤ q ω) (hp : ∀ ω, 0 ≤ p ω)
    (hd : ∀ ω, 0 < q ω → 0 < p ω)

omit [Fintype H] in
private theorem left_cost (q p : Ω → ℝ) (r : Records m Ω H W V A L)
    (S : Finset (Fin m)) (i j : Fin m) (a : H) :
    (r.left S i j).armCost (r.two q S i j a) (r.two p S i j a) =
      (Endpoint.mk id (r.vertex S i) (r.arm S i j)).armCost (r.one q S i a) (r.one p S i a) := by
  rw [Endpoint.armCost_marginal]
  simp only [two, marginal_given]
  rfl

omit [Fintype H] in
private theorem right_cost (q p : Ω → ℝ) (r : Records m Ω H W V A L)
    (S : Finset (Fin m)) (i j : Fin m) (a : H) :
    (r.right S i j).armCost (r.two q S i j a) (r.two p S i j a) =
      (Endpoint.mk id (r.vertex S j) (r.arm S j i)).armCost (r.one q S j a) (r.one p S j a) := by
  rw [Endpoint.armCost_marginal]
  simp only [two, marginal_given]
  rfl

include ref hq hp hd

theorem pair_eq (S : Finset (Fin m)) (i j : Fin m) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    let D := historyKL r.hist q p
    r.pair q p S i j = D (insert i (insert j S)) - D S -
      (D (insert i S) - D S) - (D (insert j S) - D S) + r.u q p S i j + r.u q p S j i := by
  have h := pair_chain (r.hist S) (r.joint S i j) (r.left S i j) (r.right S i j)
    _ _ _ hq hp hd (ref.single S i hi) (ref.single S j hj) (ref.double S i j hi hj hne)
  dsimp only at h
  unfold pair u
  dsimp only
  simp_rw [← left_cost q p r S i j, ← right_cost q p r S i j]
  exact h

theorem row (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    ∑ j ∈ (insert i S)ᶜ, r.u q p S i j ≤
      historyKL r.hist q p (insert i S) - historyKL r.hist q p S := by
  have he := info_congr (r.hist (insert i S)) (fun ω => (r.hist S ω, r.inc S i ω)) q p
    (fun ω ω' => by simpa only [Prod.mk.injEq] using ref.single S i hi ω ω')
  unfold info at he
  unfold historyKL u
  rw [he, ← kl_chain _ _ hq hp hd, sum_comm]
  apply sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  rcases (marginal_nonneg hq (r.hist S) a).eq_or_lt with h | h
  · simp [← h]
  have ha := lt_of_le_of_ne (marginal_nonneg hp (r.hist S) a)
    fun e => h.ne' (marginal_zero_of_zero hq hp hd _ _ e.symm)
  have hl := arm_budget (given_nn _ _ hq a) (given_nn _ _ hp a) (given_dom _ _ hq hp hd a)
    (given_sum _ _ q a h) (given_sum _ _ p a ha) (ref.arms S i hi a ha)
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [← Finset.sum_attach]
  exact hl

theorem u_nonneg (S : Finset (Fin m)) (i j : Fin m) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    0 ≤ r.u q p S i j := by
  apply sum_nonneg
  intro a _
  rcases (marginal_nonneg hq (r.hist S) a).eq_or_lt with h | h
  · simp [← h]
  apply mul_nonneg h.le
  have ha := lt_of_le_of_ne (marginal_nonneg hp (r.hist S) a)
    fun e => h.ne' (marginal_zero_of_zero hq hp hd _ _ e.symm)
  have hq' := given_nn (r.hist S) (r.joint S i j) hq a
  have hp' := given_nn (r.hist S) (r.joint S i j) hp a
  have hd' := given_dom (r.hist S) (r.joint S i j) hq hp hd a
  have h1 := given_sum (r.hist S) (r.joint S i j) q a h
  have hf := ref.fillings S i j hi hj hne a ha
  let e := r.left S i j
  rw [← left_cost q p r S i j, two, two, ← e.single_kl hq' hp' hd']
  refine kl_nonneg (marginal_nonneg hq' _) ?_ (e.single_pos hq' hp' hd') ?_
    (e.single_sum hq' hp' hd' h1 hf)
  · exact fun x => mul_nonneg (marginal_nonneg hp' _ _) (e.update_nonneg hq' hp' x)
  · simpa only [mul_one, h1] using marginal_sum (given q (r.hist S) (r.joint S i j) a) e.observe (fun _ => 1)

omit hq hd in
/-- Equation (3) with the numerical costs computed from record maps.
No conditioning hypotheses on either branch distribution are used. -/
theorem bounds (b : Bool → Ω → ℝ) (hb : ∀ s ω, 0 ≤ b s ω)
    (hdom : ∀ s ω, 0 < b s ω → 0 < p ω)
    (hb1 : ∀ s, ∑ ω, b s ω = 1) (hp1 : ∑ ω, p ω = 1) (C : ℝ)
    (hC : kl (b false) p + kl (b true) p ≤ C * m)
    {R₀ : ℕ} (hR : 0 < R₀) (hm : 4 * R₀ ≤ m) :
    let D := fun S => historyKL r.hist (b false) p S + historyKL r.hist (b true) p S
    let U := both fun s => r.u (b s) p
    let P := both fun s => r.pair (b s) p
    ∃ R, R₀ ≤ R ∧ R < 2 * R₀ ∧ profile D R ≤ 8 * C ∧
      avg R (profile D) ≤ 4 * C ∧
      avg R (atLength U) ≤ 4 * C / ((m : ℝ) - R) ∧
      avg R (atLength P) ≤ 8 * C / (R : ℝ) + 8 * C / ((m : ℝ) - R) :=
  two_branch_bounds hR hm r.hist b p C (fun s => r.u (b s) p) (fun s => r.pair (b s) p)
    hb hp hdom hb1 hp1 hC ref.empty ref.blocks
    (fun s => u_nonneg ref (hb s) hp (hdom s))
    (fun s => row ref (hb s) hp (hdom s))
    (fun s S i j hi hj hij => (pair_eq ref (hb s) hp (hdom s) S i j hi hj hij).le)

end Records
end UniversalClique.HistoryChain
