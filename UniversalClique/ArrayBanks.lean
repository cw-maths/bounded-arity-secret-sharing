module

public import UniversalClique.ArrayColumns
public import UniversalClique.ArrayPool
public import UniversalClique.LocalExclusion
public import UniversalClique.SlotCosts

/-!
# Outside kernels of a permuted array

An active coordinate joins the tested site to a member of the chosen
history. Its two-arm kernel forgets the edge label. Inactive coordinates
provide the dummy observation to the history and the original arm to
the tested site. The entire bank uses the actual history distribution.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy PartitionSampling PartitionSampling.Template
open scoped Classical

variable {m R : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (v₀ : Fin m → V)
  (hm : 2 * R ≤ m) (s : Bool)

def outsideEdge (j : Context m R) (i : Fin (m - 2 * R)) (t : Fin m → V)
    (v : V) (f : Fin R) (a x : A) : ℝ :=
  let k := bankEmb hm s j f
  if k ∈ selected hm s j then
    ∑ l, b.oriented k (site j i) (t k) v (a,x,l)
  else (if b.dummy = a then 1 else 0) * b.p (site j i) k v x

theorem outside_valid (j : Context m R) (i : Fin (m - 2 * R)) :
    BankKernel.Valid (b.outsideEdge hm s j i)
      (b.columnProb (selected hm s j) (slotEmb j) (bankEmb hm s j) i)
      (fun v f => b.p (site j i) (bankEmb hm s j f) v) := by
  have hne (f : Fin R) : bankEmb hm s j f ≠ site j i := (slot_ne_bank hm s j i f).symm
  constructor
  · intro t v f a x
    by_cases hf : bankEmb hm s j f ∈ selected hm s j
    · simp only [outsideEdge, ite_eq_left hf]
      exact sum_nonneg fun _ _ => b.oriented_nn _ _ _ _ _
    · simp only [outsideEdge, ite_eq_right hf]
      exact mul_nonneg (by split <;> norm_num) (b.p_nn _ _ _ _)
  · intro t f a
    unfold columnProb
    split
    · exact b.p_nn _ _ _ _
    · split <;> norm_num
  · exact fun _ _ _ => b.p_nn _ _ _ _
  · intro t f
    by_cases hf : bankEmb hm s j f ∈ selected hm s j <;> simp [columnProb, hf, b.p_sum]
  · exact fun _ _ => b.p_sum _ _ _
  · intro t v f a
    by_cases hf : bankEmb hm s j f ∈ selected hm s j
    · simp only [outsideEdge, columnProb, ite_eq_left hf]
      exact b.oriented_left _ _ (hne f) _ _ _
    · simp only [outsideEdge, columnProb, ite_eq_right hf, ← mul_sum, b.p_sum, mul_one]
  · intro t v f x
    by_cases hf : bankEmb hm s j f ∈ selected hm s j
    · simp only [outsideEdge, ite_eq_left hf]
      exact b.oriented_right _ _ (hne f) _ _ _
    · simp [outsideEdge, hf]

variable (q : Outcome m V A L → ℝ) (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
  (hd : ∀ z, 0 < q z → 0 < b.law z)

include hq hd in
theorem slot_dom (j : Context m R) (a : History m V A L)
    (ha : 0 < (records m V A L).slotHist q hm s j a) :
    0 < (records m V A L).slotHist b.law hm s j a :=
  (marginal_nonneg b.law_nn _ _).lt_of_ne fun he =>
    ha.ne' (marginal_zero_of_zero hq b.law_nn hd _ _ he.symm)

/-- The tested-site arm points away from an active observation, so the
two-arm kernel is ordered with the history site first. -/
def external (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hd : ∀ z, 0 < q z → 0 < b.law z) :
    Disjoint.External (Context m R) (Fin (m - 2 * R)) V (History m V A L)
      (Fin m → V) (Fin R) A A where
  hist := (records m V A L).slotHist q hm s
  summary _ := summary v₀
  column j := b.column (slotEmb j) (bankEmb hm s j)
  e := b.outsideEdge hm s
  p j := b.columnProb (selected hm s j) (slotEmb j) (bankEmb hm s j)
  r j i v f := b.p (site j i) (bankEmb hm s j f) v
  hist_nn _ := marginal_nonneg hq _
  hist_sum j := by
    simpa only [HistoryChain.Records.slotHist, mul_one, hq1] using marginal_sum q
      ((records m V A L).hist (selected hm s j)) (fun _ => 1)
  valid := b.outside_valid hm s
  support j i h ha := b.column_support v₀ (selected hm s j) (slotEmb j)
    (bankEmb hm s j) (slot_ne_bank hm s j) h (b.slot_dom hm s q hq hd j h ha) i

theorem external_reference :
    (b.external v₀ hm s q hq hq1 hd).Reference ((records m V A L).slotHist b.law hm s) := by
  refine ⟨fun _ => marginal_nonneg b.law_nn _, ?_, b.slot_dom hm s q hq hd, ?_⟩
  · intro j
    simpa only [HistoryChain.Records.slotHist, mul_one, b.law_sum] using marginal_sum b.law
      ((records m V A L).hist (selected hm s j)) (fun _ => 1)
  · intro j
    exact b.productColumns v₀ (selected hm s j) (slotEmb j)
      (bankEmb hm s j) (slot_ne_bank hm s j)

/-- Use the same permutation for the two disjoint banks and the tested
pool. Only the history distributions use the branch laws. -/
def sources (hR : 0 < R) (μ : Bool → Outcome m V A L → ℝ)
    (hμ : ∀ u z, 0 ≤ μ u z) (hμ1 : ∀ u, ∑ z, μ u z = 1)
    (hdom : ∀ u z, 0 < μ u z → 0 < b.law z) :
    Disjoint.Sources (Context m R) (Fin (m - 2 * R)) V A L (History m V A L)
      (Fin m → V) (Fin R) A A where
  w := weight
  prob := weight_nonneg
  norm := weight_sum hR
  pool := b.pool R
  first := b.external v₀ hm false (μ false) (hμ false) (hμ1 false) (hdom false)
  second := b.external v₀ hm true (μ true) (hμ true) (hμ1 true) (hdom true)

end UniversalClique.ArrayModel.Kernels
