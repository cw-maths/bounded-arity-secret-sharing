module

public import UniversalClique.ArrayEdge
public import UniversalClique.ArrayScreens
public import UniversalClique.TaggedIdentity

/-!
# Transferring a decoder test to the reindexed pair

The two marginals, the two conditional means and the shared edge law
identify the entire decoder observation. This applies to a decoder with
arbitrary dependence on both sites and the pair-only label.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open RelativeEntropy HistoryChain PartitionSampling PartitionSampling.Template TaggedPair
open scoped Classical

variable {m R : ℕ} {V A L Z : Type} [Fintype V] [Fintype A] [Fintype L] [Fintype Z]
  (b : Kernels m V A L) (hm : 2 * R ≤ m)
  (d : Fin m → Fin m → Site m V A → Site m V A → L → Bool)
  (s : Bool) (j : Context m R) (a : History m V A L) (i k : Fin (m - 2 * R))
  (hne : i ≠ k) (ha : 0 < marginal b.law ((records m V A L).hist (selected hm s j)) a)
  (q : Z → ℝ) (l u : Z → LocalSite m R V A) (lab : Z → L) (fail : Z → Bool)

def port (i : Fin (m - 2 * R)) (x : LocalSite m R V A) : V × A := (x.1.1,x.1.2 i)

include hne ha

theorem pair_test (hq : ∀ z, 0 ≤ q z)
    (hl : marginal ((records m V A L).one b.law (selected hm s j) (site j i) a)
      ((reading hm V A L).obs j i) = marginal q l)
    (hu : marginal ((records m V A L).one b.law (selected hm s j) (site j k) a)
      ((reading hm V A L).obs j k) = marginal q u)
    (ht : Side q l u lab (port (m := m) (R := R) k) ∧
      Side q u l lab (port (m := m) (R := R) i) ∧
      Edge q l u lab (port (m := m) (R := R) k) (port (m := m) (R := R) i)
        (b.w (site j i)) (b.w (site j k)) (b.oriented (site j i) (site j k)))
    (hf : ∀ z, fail z = true ↔ d (site j i) (site j k) ((recode hm V A j).symm (l z))
      ((recode hm V A j).symm (u z)) (lab z) ≠ s)
    (f g : LocalSite m R V A → ℝ) :
    (∑ z ∈ (tests d).event s (site j i) (site j k),
      (records m V A L).two b.law (selected hm s j) (site j i) (site j k) a z *
        (f ((reading hm V A L).obs j i z.1) * g ((reading hm V A L).obs j k z.2.1))) =
      ∑ z, q z * (if fail z then f (l z) * g (u z) else 0) := by
  let S := selected hm s j
  let p := (records m V A L).two b.law S (site j i) (site j k) a
  let o := (reading hm V A L).obs j
  have hi := site_fresh hm s j i
  have hk := site_fresh hm s j k
  have hne' := site_ne j hne
  have ml : marginal p (o i ∘ Prod.fst) = marginal q l := by
    rw [← hl]
    have h := marginal_given ((records m V A L).hist S)
      ((records m V A L).joint S (site j i) (site j k)) b.law Prod.fst a
    change marginal p (o i ∘ Prod.fst) =
      marginal (given b.law _ (Prod.fst ∘ (records m V A L).joint S (site j i) (site j k)) a) (o i)
    rw [← h]
    exact (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p Prod.fst (o i))).symm
  have mu : marginal p (o k ∘ fun z => z.2.1) = marginal q u := by
    rw [← hu]
    have h := marginal_given ((records m V A L).hist S)
      ((records m V A L).joint S (site j i) (site j k)) b.law (fun z => z.2.1) a
    change marginal p _ =
      marginal (given b.law _ ((fun z => z.2.1) ∘ (records m V A L).joint S (site j i) (site j k)) a) (o k)
    rw [← h]
    exact (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p (fun z => z.2.1) (o k))).symm
  let F := fun x y c =>
    if d (site j i) (site j k) ((recode hm V A j).symm x) ((recode hm V A j).symm y) c ≠ s
    then f x * g y else 0
  have htst := identify (p := p) (given_nn _ _ b.law_nn a) hq ml mu
    ((b.tagged_left S _ _ hi hk hne' a).map (o i) (o k) _ (fun _ => rfl))
    ((b.tagged_right S _ _ hi hk hne' a).map (o k) (o i) _ (fun _ => rfl))
    ((b.tagged_edge S _ _ hi hk hne' a ha).map (o i) (o k) _ _ (fun _ => rfl) (fun _ => rfl))
    ht.1 ht.2.1 ht.2.2 F
  unfold Records.Tests.event
  rw [Finset.sum_filter]
  simpa only [F, p, S, o, tests, reading, Function.comp_apply, Equiv.symm_apply_apply,
    hf, mul_ite, mul_zero] using! htst

end UniversalClique.ArrayModel.Kernels
