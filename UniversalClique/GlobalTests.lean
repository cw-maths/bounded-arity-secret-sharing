module

public import UniversalClique.ConditionalRaw
public import UniversalClique.SlotCosts
public import UniversalClique.SupportedTest

/-!
# Global observations and their conditional tests

A single observation map for each site and a single decoder for each
ordered pair serve both branches. The conditional probability hypotheses
below concern the reference only. Branch laws need absolute continuity,
with no independence requirement.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.HistoryChain.Records

open RelativeEntropy PartitionSampling PartitionSampling.Template
open _root_.UniversalClique.Disjoint
open scoped Classical

/-- Global observations and the same decoder evaluated on a full pair
increment. The latter may read the label shared by the pair. -/
structure Tests (m : ℕ) (Ω W L Y : Type) where
  view : Fin m → Ω → Y
  answer : Fin m → Fin m → Ω → Bool
  read : Fin m → Fin m → W × W × L → Bool

variable {m R : ℕ} {Ω H W V A L Y X Z : Type}
  (r : Records m Ω H W V A L) (d : Tests m Ω W L Y)

def Tests.CorrectReading : Prop :=
  ∀ S i k, i ∉ S → k ∉ S → i ≠ k → ∀ z,
    d.read i k (r.joint S i k z) = d.answer i k z

variable [Fintype Ω] [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L]
    [Fintype Y] [Fintype X] [Fintype Z] (q p : Ω → ℝ)

def Tests.loss (s : Bool) (i k : Fin m) : ℝ :=
  ∑ z, q z * (if d.answer i k z ≠ s then 1 else 0)

def Tests.error (s : Bool) : ℝ :=
  (∑ i, ∑ k, if i = k then 0 else d.loss q s i k) / ((m : ℝ) * (m - 1 : ℝ))

def Tests.privacy (μ : Bool → Ω → ℝ) : ℝ :=
  (∑ i, MergeUpper.tv (marginal (μ false) (d.view i)) (marginal (μ true) (d.view i))) / m

def Tests.event (s : Bool) (i k : Fin m) : Finset (W × W × L) :=
  Finset.univ.filter fun z => d.read i k z ≠ s

structure Model : Prop extends r.Reference p where
  independent : ∀ S i k, i ∉ S → k ∉ S → i ≠ k → ∀ a, 0 < marginal p (r.hist S) a →
    IndependentVertices (r.left S i k) (r.right S i k) (r.two p S i k a)

structure Change : Prop where
  nn : ∀ z, 0 ≤ q z
  norm : ∑ z, q z = 1
  dom : ∀ z, 0 < q z → 0 < p z

variable (hm : 2 * R ≤ m) (s : Bool)

abbrev Slots (m R : ℕ) := Fin (m - 2 * R)

def Tests.failure (t : Ticket m R H) : Finset (W × W × L) :=
  d.event s (site t.1 t.2.2.val.1) (site t.1 t.2.2.val.2)

/-- A reordering of each site into internal and two external groups of
arms. The order is shared between the two branches. -/
structure Reading (m R : ℕ) (W Y X : Type) where
  obs : Context m R → Slots m R → W → X
  recode : Context m R → Slots m R → Y → X
  onto : ∀ j i, Function.Surjective (obs j i)

variable (o : Reading m R W Y X)
  (b : BranchTest (Context m R) H (Slots m R) X V A Z)

/-- Identities between the global reference and its local presentation
after selecting the history. All tests are unrestricted functions. -/
structure Fits : Prop where
  outer : b.w = weight
  history : b.hist = r.slotHist q hm s
  view : ∀ j i, o.obs j i ∘ r.inc (selected hm s j) (site j i) =
    o.recode j i ∘ d.view (site j i)
  single : ∀ j i a, 0 < marginal p (r.hist (selected hm s j)) a →
    marginal (r.one p (selected hm s j) (site j i) a) (o.obs j i) = b.site j i a
  screen : ∀ t : Ticket m R H, 0 < r.slotHist p hm s t.1 t.2.1 →
    Screens (r.slotLaw p hm s t) (d.failure s t) Prod.fst (fun z => z.2.1)
      (o.obs t.1 t.2.2.val.1) ∧
    Screens (r.slotLaw p hm s t) (d.failure s t) (fun z => z.2.1) Prod.fst
      (o.obs t.1 t.2.2.val.2)
  pair : ∀ j a i k, i ≠ k → 0 < r.slotHist p hm s j a → ∀ f g : X → ℝ,
    (∑ z ∈ d.event s (site j i) (site j k),
      r.two p (selected hm s j) (site j i) (site j k) a z *
        (f (o.obs j i z.1) * g (o.obs j k z.2.1))) =
      ∑ z, b.pair j a i k z *
        (if b.fail j i k z then f (b.left j i k z) * g (b.right j i k z) else 0)

def raw := b.fromRecords r q p (selected hm s) site o.obs o.onto

variable {r d q p hm s b o}

omit [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L] in
theorem slot_support (hq : ∀ z, 0 ≤ q z) (t : Ticket m R H)
    (ht : 0 < r.slotMass q hm s t) : 0 < r.slotHist q hm s t.1 t.2.1 := by
  refine (marginal_nonneg hq _ _).lt_of_ne fun h => ht.ne' ?_
  unfold slotMass testMass
  rw [show r.slotHist q hm s t.1 t.2.1 = 0 from h.symm, mul_zero, zero_div]

omit [Fintype H] [Fintype W] [Fintype V] [Fintype A] [Fintype L] in
theorem Change.support (h : Change q p) (hp : ∀ z, 0 ≤ p z)
    {j : Context m R} {a : H} (ha : 0 < r.slotHist q hm s j a) :
    0 < r.slotHist p hm s j a :=
  (marginal_nonneg hp _ _).lt_of_ne fun he =>
    ha.ne' (marginal_zero_of_zero h.nn hp h.dom _ _ he.symm)

omit [Fintype V] [Fintype A] [Fintype Y] in
theorem global_error (hd : d.CorrectReading r) (hq : ∀ z, 0 ≤ q z) (hm : 2 * R ≤ m)
    (s : Bool) (hn : 2 ≤ m - 2 * R) (hr : 0 < R) :
    (∑ t, r.slotMass q hm s t * ∑ z ∈ d.failure s t, r.slotLaw q hm s t z) = d.error q s := by
  refine sample_error hm hn hr s (r.slotHist q hm s)
    (fun t => ∑ z ∈ d.failure s t, r.slotLaw q hm s t z) (d.loss q s) ?_
  intro j i k hne
  refine (r.failure hq (selected hm s j) (site j i) (site j k)
    (d.event s (site j i) (site j k))).trans ?_
  simp only [Tests.event, Finset.mem_filter, Finset.mem_univ, true_and, Tests.loss,
    hd _ _ _ (site_fresh hm s j i) (site_fresh hm s j k) (site_ne j hne)]

end UniversalClique.HistoryChain.Records
