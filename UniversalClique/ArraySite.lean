module

public import UniversalClique.ArrayBanks
public import UniversalClique.ArrayPosterior
public import UniversalClique.ArrayReading

/-!
# Reordering the conditional arm law

An outside arm facing the selected history uses the kernel conditioned
on the observed arm. All other arms, including the opposite bank, retain
their original laws. The three groups together give the full site law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy PartitionSampling PartitionSampling.Template
open scoped Classical

variable {m R : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
  (b : Kernels m V A L) (v₀ : Fin m → V)
  (hm : 2 * R ≤ m) (s : Bool) (j : Context m R) (i : Fin (m - 2 * R))
  (a : History m V A L)

/-- The unused bank is disjoint from the entire selected history. -/
theorem unused (f : Fin R) : bankEmb hm (!s) j f ∉ selected hm s j := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_map.mp h
  obtain ⟨g,_,rfl⟩ := mem_map.mp hk
  have hg := j.2.injective he
  have hp := congrArg Fin.val hg
  cases s <;> simp [bank] at hp <;> omega

theorem outside_fill (ha : 0 < marginal b.law ((records m V A L).hist (selected hm s j)) a)
    (v : V) (f : Fin R) (x : A) :
    BankKernel.fill (b.outsideEdge hm s j i)
      (b.columnProb (selected hm s j) (slotEmb j) (bankEmb hm s j) i)
      (fun v f => b.p (site j i) (bankEmb hm s j f) v) (summary v₀ a) v f
      (b.column (slotEmb j) (bankEmb hm s j) i a f) x =
    b.posterior v₀ (selected hm s j) (site j i) a v (bankEmb hm s j f) x := by
  by_cases hf : bankEmb hm s j f ∈ selected hm s j
  · have hc := b.exposed_pos v₀ _ _ (site_fresh hm s j i) a ha _ hf
    have hn : b.columnProb (selected hm s j) (slotEmb j) (bankEmb hm s j) i
        (summary v₀ a) f (b.column (slotEmb j) (bankEmb hm s j) i a f) ≠ 0 := by
      simp only [columnProb, ite_eq_left hf]
      exact hc.ne'
    rw [BankKernel.fill, ite_eq_right hn]
    simp only [outsideEdge, columnProb, posterior, ite_eq_left hf]
    rfl
  · have hne : site j i ≠ bankEmb hm s j f := slot_ne_bank hm s j i f
    simp only [BankKernel.fill, columnProb, outsideEdge, posterior, armLaw, ite_eq_right hf,
      ite_eq_right hne]
    split <;> simp

variable (hR : 0 < R) (μ : Bool → Outcome m V A L → ℝ)
    (hμ : ∀ u z, 0 ≤ μ u z) (hμ1 : ∀ u, ∑ z, μ u z = 1)
    (hdom : ∀ u z, 0 < μ u z → 0 < b.law z)

theorem outside_post (ha : 0 < marginal b.law ((records m V A L).hist (selected hm s j)) a)
    (v : V) (x : Fin m → A) :
    (b.external v₀ hm s (μ s) (hμ s) (hμ1 s) (hdom s)).bank.post j i a v (x ∘ bankEmb hm s j) =
      ∏ f, b.posterior v₀ (selected hm s j) (site j i) a v (bankEmb hm s j f)
        (x (bankEmb hm s j f)) := by
  simp only [Disjoint.External.bank, BankKernel.posterior]
  refine prod_congr rfl fun f _ => ?_
  exact b.outside_fill v₀ hm s j i a ha v f _

theorem outside_prior (v : V) (x : Fin m → A) :
    (b.external v₀ hm (!s) (μ (!s)) (hμ (!s)) (hμ1 (!s)) (hdom (!s))).bank.prior j i v
      (x ∘ bankEmb hm (!s) j) =
      ∏ f, b.posterior v₀ (selected hm s j) (site j i) a v (bankEmb hm (!s) j f)
        (x (bankEmb hm (!s) j f)) := by
  simp only [Disjoint.External.bank, BankKernel.original]
  refine prod_congr rfl fun f _ => ?_
  have hne : site j i ≠ bankEmb hm (!s) j f := slot_ne_bank hm (!s) j i f
  simp only [posterior, ite_eq_right (unused hm s j f), armLaw, ite_eq_right hne]
  rfl

theorem inside_mass (x : Site m V A) :
    (b.pool R).core.p j i (x.1,x.2 ∘ slotEmb j) =
      b.w (site j i) x.1 * ∏ k, b.posterior v₀ (selected hm s j) (site j i) a x.1 (slotEmb j k)
        (x.2 (slotEmb j k)) := by
  have hf (k) : slotEmb j k ∉ selected hm s j := site_fresh hm s j k
  simp only [posterior, ite_eq_right (hf _)]
  rfl

/-- With the first history retained, the other outside bank stays at its prior. -/
theorem recode_mass₀ (j : Context m R) (i : Fin (m - 2 * R)) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist (selected hm false j)) a)
    (x : Site m V A) :
    (b.sources v₀ hm hR μ hμ hμ1 hdom).plan.single₀ j i a (recode hm V A j x) =
      b.w (site j i) x.1 * ∏ k, b.posterior v₀ (selected hm false j) (site j i) a x.1 k (x.2 k) := by
  let u := b.external v₀ hm false (μ false) (hμ false) (hμ1 false) (hdom false)
  let w := b.external v₀ hm (!false) (μ (!false)) (hμ (!false)) (hμ1 (!false)) (hdom (!false))
  change (b.pool R).core.p j i (x.1,x.2 ∘ slotEmb j) *
    u.bank.post j i a x.1 (x.2 ∘ bankEmb hm false j) *
    w.bank.prior j i x.1 (x.2 ∘ bankEmb hm (!false) j) = _
  unfold u w
  rw [b.inside_mass v₀ hm false j i a, b.outside_post v₀ hm false j i a μ hμ hμ1 hdom ha,
    b.outside_prior v₀ hm false j i a μ hμ hμ1 hdom, prod_coordinates hm j]
  simp only [Bool.not_false, mul_assoc]

/-- With the second history retained, the first outside bank stays at its prior. -/
theorem recode_mass₁ (j : Context m R) (i : Fin (m - 2 * R)) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist (selected hm true j)) a)
    (x : Site m V A) :
    (b.sources v₀ hm hR μ hμ hμ1 hdom).plan.single₁ j i a (recode hm V A j x) =
      b.w (site j i) x.1 * ∏ k, b.posterior v₀ (selected hm true j) (site j i) a x.1 k (x.2 k) := by
  let u := b.external v₀ hm (!true) (μ (!true)) (hμ (!true)) (hμ1 (!true)) (hdom (!true))
  let w := b.external v₀ hm true (μ true) (hμ true) (hμ1 true) (hdom true)
  change (b.pool R).core.p j i (x.1,x.2 ∘ slotEmb j) *
    u.bank.prior j i x.1 (x.2 ∘ bankEmb hm (!true) j) *
    w.bank.post j i a x.1 (x.2 ∘ bankEmb hm true j) = _
  unfold u w
  rw [b.inside_mass v₀ hm true j i a, b.outside_prior v₀ hm true j i a μ hμ hμ1 hdom,
    b.outside_post v₀ hm true j i a μ hμ hμ1 hdom ha, prod_coordinates hm j]
  simp only [Bool.not_true, mul_assoc]

end UniversalClique.ArrayModel.Kernels
