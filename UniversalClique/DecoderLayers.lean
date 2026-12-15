module

public import UniversalClique.ReplicaInputs
public import UniversalClique.ReplicaLayer
public import UniversalClique.LocalProducts
public import UniversalClique.NestedAtoms

/-!
# The two decoder layers in (7)

First control the pair outputs over a long interval of depths. Its
lower endpoint d determines all the single-site decoder outputs that
the pair kernels can use. Choose a depth k inside that interval to
stabilize the entire tuple of site outputs. Keep the native observations
and the positive decoder probes through k in the joint comparison.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {I Ω Y J A : Type} [Fintype I] {D : ℕ}

/-- Filter the common display to the native entries for one site
and the decoder probes with no zero copies. -/
def siteInput (i : I) (k : ℕ) (w : Display I Y D) : Display I Y D :=
  fun b a => if Local {i} k b a then w b a else none

theorem site_local (m : Marks I Ω Y D) (i : I) (k : ℕ) :
    Reads (fun z => siteInput i k (base m k z)) (small m {i} k) := by
  intro x y he
  apply (display_eq m).mpr
  intro b a ha
  have ht := congrFun (congrFun he b) a
  have hb : Old k a ∧ (b = true → zeros a = ∅) := by
    refine ⟨ha.1.1,fun hh => eq_empty_iff_forall_notMem.mpr ?_⟩
    intro j hj
    exact ha.1.2 hh (singleton_subset_iff.mpr ((mem_singleton.mp (ha.2 hj)) ▸ hj))
  simpa only [siteInput,ite_eq_left ha,base,display,ite_eq_left hb,Option.some.injEq] using ht

theorem pair_rest (m : Marks I Ω Y D) (S : Finset I) (hS : S.card = 2)
    {d k : ℕ} (hd : d ≤ k) :
    Reads (rest m S k) (fun z => ((fun i => site m d i z),base m k z)) := by
  intro x y he
  refine Prod.ext (funext fun i => ?_) (rest_base m S (card_pos.mp (by omega)) k x y he)
  have hn : ¬ S ⊆ {i} := by
    intro h
    have hh := card_le_card h
    rw [hS,card_singleton] at hh
    omega
  exact site_reads m d i x y (rest_block m hn hd x y he)

variable [Fintype J] [Fintype A] [Fintype Ω] [Fintype Y]

def DecoderLaw (p : Ω → ℝ) (m : Marks I Ω Y D) (s : J → Finset I)
    (x : J → Ω → A) (d k : ℕ) (ε : ℝ) : Prop :=
  Sequential p (base m k) (site m d) x (fun i => siteInput i k)
    (fun j => pairInput (s j) d) ε

theorem decoder_of_energy [Nonempty A] (p : Ω → ℝ) (m : Marks I Ω Y D)
    (s : J → Finset I) (x : J → Ω → A) {e d : ℕ} (k : Fin D) (he : e ≤ d)
    (hd : d ≤ k.val) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (hcard : ∀ j, (s j).card = 2) (hinj : Function.Injective s)
    (hx : ∀ j, Reads (block m (s j) e) (x j)) (ε δ η : ℝ)
    (ht : (Fintype.card (J → A) : ℝ) * (∑ _j : J, δ) / 2 ≤ ε / 2)
    (hu : (Fintype.card (I → SiteValue I Y d) : ℝ) * (∑ _i : I, η) / 2 ≤ ε / 2)
    (hpair : ∀ j a, Real.sqrt (energy p (atom (x j) a) (small m (s j) (k.val+1)) -
      energy p (atom (x j) a) (small m (s j) d)) ≤ δ)
    (hsite : ∀ i b, Real.sqrt (energy p (atom (site m d i) b) (small m {i} (k.val+1)) -
      energy p (atom (site m d i) b) (small m {i} k.val)) ≤ η) :
    DecoderLaw p m s x d k.val ε := by
  have ha (i j) (hne : i ≠ j) : ¬ s i ⊆ s j := by
    intro h
    exact hne (hinj (eq_of_subset_of_card_le h (by rw [hcard,hcard])))
  have hb (i j : I) (hne : i ≠ j) : ¬ ({i} : Finset I) ⊆ {j} :=
    fun h => hne (mem_singleton.mp (singleton_subset_iff.mp h))
  have h₁ := (layer_tv p m s x (fun z => ((fun i => site m d i z),base m k.val z)) k
    he hd hp hp1 hs ha hx (fun j => pair_rest m _ (hcard j) hd) δ hpair).trans ht
  have h₂ := (layer_tv p m (fun i => {i}) (site m d) (base m k.val) k
    hd le_rfl hp hp1 hs hb (site_reads m d)
    (fun i => rest_base m _ (singleton_nonempty i) k.val) η hsite).trans hu
  have hh := sequential_of_layers p (base m k.val) (site m d) x
    (fun i => siteInput i k.val) (fun j => pairInput (s j) d)
    (fun i => small m {i} k.val) (fun j => small m (s j) d)
    (ε/2) (ε/2) hp (fun i => site_local m i k.val)
    (fun j => pair_reads m _ (hcard j) hd k.isLt.le) h₁ h₂
  simp only [add_halves] at hh
  exact hh

end UniversalClique.Replica
