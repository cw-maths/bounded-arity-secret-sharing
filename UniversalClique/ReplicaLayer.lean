module

public import UniversalClique.ReplicaFactor

/-!
# A decoder layer with separate prediction and testing depths

The output uses probes up to depth e. Its kernel reads a local view
at a possibly larger depth d. The test and retained observations may
use probes through an even larger depth k. Exchanging the zero copies
with probe k bounds the error by the energy gain from d to k + 1.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy
open scoped Classical

variable {I Ω Y J A H : Type} [Fintype I] [DecidableEq I] [Fintype Ω] {D : ℕ}

theorem layer_residual (p : Ω → ℝ) (m : Marks I Ω Y D) (S : Finset I)
    (x : Ω → A) (a : A) (k : Fin D) {e d : ℕ} (he : e ≤ d) (hd : d ≤ k.val)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (hx : Reads (block m S e) x) (f : Ω → ℝ) (hf : Reads (rest m S k.val) f)
    (hb : ∀ z, |f z| ≤ 1) :
    |∑ z, p z * ((atom x a z - kernel p x (small m S d) z a) * f z)| ≤
      Real.sqrt (energy p (atom x a) (small m S (k.val+1)) -
        energy p (atom x a) (small m S d)) := by
  obtain ⟨σ,hpσ,hm⟩ := hs S k
  have hX (z : Ω) : atom x a (σ z) = atom x a z := by
    simp only [atom,hx _ _ (block_fixed m S k σ hm (he.trans hd) z)]
  have hv (z) := small_in_block m S d _ _ (block_fixed m S k σ hm hd z)
  have hr : Reads (small m S (k.val+1)) (f ∘ σ) :=
    fun y z h => hf _ _ (rest_exposed m S k σ hm y z h)
  simpa only [one_mul,kernel] using swap_bound p (atom x a) (small m S d)
    (small m S (k.val+1)) f σ hp hp1 hpσ hX hv hr
    (small_mono m S (hd.trans (Nat.le_succ _))) hb zero_le_one

/-- The retained record may include any data that each competing
view can read. The bound is independent of its alphabet. -/
theorem layer_tv [Fintype J] [Fintype A] [Fintype H] (p : Ω → ℝ)
    (m : Marks I Ω Y D) (s : J → Finset I) (x : J → Ω → A) (h : Ω → H)
    (k : Fin D) {e d : ℕ} (he : e ≤ d) (hd : d ≤ k.val)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (ha : ∀ i j, i ≠ j → ¬ s i ⊆ s j) (hx : ∀ i, Reads (block m (s i) e) (x i))
    (hr : ∀ i, Reads (rest m (s i) k.val) h) (δ : ℝ)
    (hen : ∀ i a, Real.sqrt (energy p (atom (x i) a) (small m (s i) (k.val+1)) -
      energy p (atom (x i) a) (small m (s i) d)) ≤ δ) :
    MergeUpper.tv (marginal p (fun z => ((fun i => x i z),h z)))
      (fun w => marginal (fun z => p z * ∏ i, kernel p (x i) (small m (s i) d) z (w.1 i))
        h w.2) ≤ (Fintype.card (J → A) : ℝ) * (∑ _i : J, δ) / 2 := by
  refine product_tv p x (fun i => small m (s i) d) (fun i => rest m (s i) k.val)
    h (fun _ => δ) hp ?_ ?_
  · intro i
    refine ⟨hr i,fun j hne => ⟨?_,?_⟩⟩
    · exact fun a b h' => hx j a b (rest_block m (ha i j hne) (he.trans hd) a b h')
    exact fun a b h' => small_in_block m (s j) d a b (rest_block m (ha i j hne) hd a b h')
  intro i a f hf hb
  exact (layer_residual p m (s i) (x i) a k he hd hp hp1 hs
    (hx i) f hf hb).trans (hen i a)

end UniversalClique.Replica
