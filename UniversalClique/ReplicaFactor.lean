module

public import UniversalClique.ReplicaView
public import UniversalClique.ReplicaProduct
public import UniversalClique.AtomDepth
public import UniversalClique.KernelProduct

/-!
# Product approximation for a layer of decoder observations

The zero-copy supports form an antichain. Taking the singletons gives
the site layer of (7), while taking the distinct unordered pairs gives
the pair layer. The error bound is uniform in the alphabet of the base.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {I Ω Y J A : Type} [Fintype I] [DecidableEq I] {D : ℕ}

omit [DecidableEq I] in
theorem common_small (m : Marks I Ω Y D) (s : J → Finset I)
    (hs : ∀ i j, i ≠ j → ¬ s i ⊆ s j) (d : ℕ) (i : J) :
    Reads (common m s d) (small m (s i) d) := by
  apply display_reads
  intro b a hv j
  by_cases he : j = i
  · exact he.symm ▸ hv.1
  exact ⟨hv.1.1,fun _ h => hs j i he (h.trans hv.2)⟩

theorem local_residual [Fintype Ω] (p : Ω → ℝ) (m : Marks I Ω Y D)
    (S : Finset I) (x : Ω → A) (a : A) (d : Fin D) {e : ℕ} (he : e ≤ d.val)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (hx : Reads (block m S e) x) (f : Ω → ℝ) (hf : Reads (rest m S d.val) f)
    (hb : ∀ z, |f z| ≤ 1) :
    |∑ z, p z * ((atom x a z - kernel p x (small m S d.val) z a) * f z)| ≤
      Real.sqrt (energy p (atom x a) (small m S (d.val+1)) -
        energy p (atom x a) (small m S d.val)) := by
  obtain ⟨σ,hpσ,hm⟩ := hs S d
  have hX (z : Ω) : atom x a (σ z) = atom x a z := by
    simp only [atom,hx _ _ (block_fixed m S d σ hm he z)]
  have hv (z) := small_in_block m S d.val _ _ (block_fixed m S d σ hm le_rfl z)
  have hr : Reads (small m S (d.val+1)) (f ∘ σ) :=
    fun y z h => hf _ _ (rest_exposed m S d σ hm y z h)
  simpa only [one_mul,kernel] using swap_bound p (atom x a) (small m S d.val)
    (small m S (d.val+1)) f σ hp hp1 hpσ hX hv hr (small_mono m S (Nat.le_succ _))
    hb zero_le_one

/-- The visible common data are retained in the comparison. The local
kernels used on the right can be evaluated on those data by common_small. -/
def discrepancy [Fintype Ω] [Fintype J] [Fintype A] [Fintype Y]
    (p : Ω → ℝ) (m : Marks I Ω Y D) (s : J → Finset I) (x : J → Ω → A) (d : ℕ) : ℝ :=
  MergeUpper.tv (marginal p (fun z => ((fun i => x i z),common m s d z)))
    (fun w => marginal (fun z => p z * ∏ i, kernel p (x i) (small m (s i) d) z (w.1 i))
      (common m s d) w.2)

/-- The number of extra layers is fixed before the experiment. It is
enough to require symmetry under specific within-site replica exchanges. -/
theorem factor (J A : Type) [Fintype J] [Fintype A] (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I Ω Y : Type) [Fintype I] [DecidableEq I] [Fintype Ω]
      [Fintype Y] (p : Ω → ℝ) (m : Marks I Ω Y D) (s : J → Finset I) (x : J → Ω → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Replica.Swaps p m →
      (∀ i j, i ≠ j → ¬ s i ⊆ s j) → (∀ i, Reads (block m (s i) e) (x i)) →
      ∃ d : ℕ, e ≤ d ∧ d < N ∧ discrepancy p m s x d ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := tv_tolerance J A ε hε
  obtain ⟨N,hN,H⟩ := atom_depth J A e δ hδ
  refine ⟨N,hN,?_⟩
  intro D hD I Ω Y _ _ _ _ p m s x hp hp1 hs ha hx
  obtain ⟨d,hd,hen⟩ := H Ω _ p x (fun i => small m (s i)) hp hp1
    (fun i _ => small_mono m (s i) (Nat.le_succ _))
  refine ⟨d.val,hd,d.isLt,?_⟩
  apply le_trans _ ht
  refine product_tv p x (fun i => small m (s i) d.val) (fun i => rest m (s i) d.val)
    (common m s d.val) (fun _ => δ) hp ?_ ?_
  · intro i
    refine ⟨rest_common m s d.val i,fun j hne => ⟨?_,?_⟩⟩
    · exact fun a b h => hx j a b (rest_block m (ha i j hne) hd a b h)
    exact fun a b h => small_in_block m (s j) _ a b
      (rest_block m (ha i j hne) le_rfl a b h)
  intro i a f hf hb
  exact (local_residual p m (s i) (x i) a ⟨d.val,d.isLt.trans_le hD⟩ hd hp hp1 hs
    (hx i) f hf hb).trans (hen i a)

/-- The product reference of independent replicas given public data
provides every swap in the preceding theorem. -/
theorem product_factor (J A : Type) [Fintype J] [Fintype A] (e : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I] [DecidableEq I]
      [Fintype W] [Fintype X] [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ)
      (f : Bool → W → (I → Option X) → Y) (s : J → Finset I)
      (x : J → Space I W X D → A), (∀ w, 0 ≤ r w) → (∑ w, r w = 1) →
      (∀ w i y, 0 ≤ p w i y) → (∀ w i, ∑ y, p w i y = 1) →
      (∀ i j, i ≠ j → ¬ s i ⊆ s j) → (∀ i, Reads (block (read f) (s i) e) (x i)) →
      ∃ d : ℕ, e ≤ d ∧ d < N ∧ discrepancy (product r p) (read f) s x d ≤ ε := by
  obtain ⟨N,hN,H⟩ := factor J A e ε hε
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ _ r p f s x hr hr1 hp hp1
  exact H D hD I _ Y (product r p) (read f) s x (product_nn r p hr hp)
    (product_sum r p hr1 hp1) (product_swap r p f)

end UniversalClique.Replica
