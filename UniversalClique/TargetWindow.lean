module

public import UniversalClique.TargetLayers
public import UniversalClique.NestedAtomsJump

/-!
# Separating kernel depth from retained depth

The native record may use all l positive rows, although a site kernel
only uses the first k rows, and a pair kernel only the first d.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

/-- The depth bound is chosen before the set of ambient roles, the
mark alphabet and the law. The site alphabet at each depth can be
prescribed independently of the native marks. -/
theorem predicted_target_window (V J A : Type) [Fintype V] [Fintype J] [Fintype A] [Nonempty A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] [∀ d, Nonempty (B d)]
    (e : ℕ) (ε : ℝ) (hε : 0 < ε) (next : ℕ → ℕ) (hn : ∀ j, j < next j) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I Ω Y : Type) [Fintype I] [Fintype Ω] [Fintype Y]
      (p : Ω → ℝ) (m : Marks I Ω Y D) (a : V ↪ I) (s : J → Finset V)
      (x : J → Ω → A) (u : ∀ d, V → Ω → B d),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Replica.Swaps p m →
      (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block m ((s j).map a) e) (x j)) →
      (∀ d i, Reads (block m {a i} d) (u d i)) →
      (∀ j d k, e ≤ d → d ≤ k → k ≤ D →
        Reads (fun z => targetPairInput a (s j) d ((fun i => u d i z),base m k z))
          (small m ((s j).map a) d)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ next k ≤ N ∧ ∀ l, k ≤ l → l < next k →
        PredictedWindow p p m a s x (u d) d k l ε := by
  have hhalf : 0 < ε/2 := half_pos hε
  obtain ⟨δ,hδ,ht⟩ := tv_tolerance J A (ε/2) hhalf
  choose η hη hv using fun d => tv_tolerance V (B (e+d)) (ε/2) hhalf
  obtain ⟨N,hN,H⟩ := nested_atoms_jump J V A (fun d => B (e+d)) δ hδ η hη
    (fun j => next (e+j)) (fun j => (Nat.le_add_left _ _).trans_lt (hn _))
  refine ⟨e+N,by omega,?_⟩
  intro D hD I Ω Y _ _ _ p m a s x u hp hp1 hs hcard hinj hx hu hr
  obtain ⟨d,k,hd,hk,hpair,hsite⟩ := H Ω _ _ p x (fun d => u (e+d))
    (fun j t => small m ((s j).map a) (e+t)) (fun i t => small m {a i} (e+t)) hp hp1
    (fun _ _ => small_mono m _ (Nat.le_succ _)) (fun _ _ => small_mono m _ (Nat.le_succ _))

  have hdk : e+d ≤ e+k := Nat.add_le_add_left hd _
  have he := Nat.le_add_right e d
  refine ⟨e+d,e+k,he,hdk,by omega,?_⟩
  intro l hkl hl
  have hlD : l < D := by omega
  refine predicted_window_of_energy p m a s x (u (e+d)) ⟨l,hlD⟩ he hdk hkl hp hp1 hs hcard hinj
    hx (hu _) (fun j => hr j _ _ he (hdk.trans hkl) hlD.le)
    ε δ (η d) ht (hv d) ?_ ?_
  · intro i b
    refine (Real.sqrt_le_sqrt (sub_le_sub ?_ le_rfl)).trans (hpair i b)
    rw [← sub_nonneg,← step _ _ _ _ hp (small_mono m _ (show l+1 ≤ e + next (e+k) by omega))]
    exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
  intro i b
  refine (Real.sqrt_le_sqrt (sub_le_sub ?_ le_rfl)).trans (hsite i b)
  rw [← sub_nonneg,← step _ _ _ _ hp (small_mono m _ (show l+1 ≤ e + next (e+k) by omega))]
  exact sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
theorem target_window (V J A : Type) [Fintype V] [Fintype J] [Fintype A] [Nonempty A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] [∀ d, Nonempty (B d)]
    (e : ℕ) (ε : ℝ) (hε : 0 < ε) (next : ℕ → ℕ) (hn : ∀ j, j < next j) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I Ω Y : Type) [Fintype I] [Fintype Ω] [Fintype Y]
      (p : Ω → ℝ) (m : Marks I Ω Y D) (a : V ↪ I) (s : J → Finset V)
      (x : J → Ω → A) (u : ∀ d, V → Ω → B d),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Replica.Swaps p m →
      (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block m ((s j).map a) e) (x j)) →
      (∀ d i, Reads (block m {a i} d) (u d i)) →
      (∀ j d k, e ≤ d → d ≤ k → k ≤ D →
        Reads (fun z => targetPairInput a (s j) d ((fun i => u d i z),base m k z))
          (small m ((s j).map a) d)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ next k ≤ N ∧ ∀ l, k ≤ l → l < next k →
        WindowLaw p m a s x (u d) d k l ε := by
  obtain ⟨N,hN,H⟩ := predicted_target_window V J A B e ε hε next hn
  refine ⟨N,hN,?_⟩
  intro D hD I Ω Y _ _ _ p m a s x u hp hp1 hs hcard hinj hx hu hr
  obtain ⟨d,k,hd,hk,hkn,F⟩ := H D hD I Ω Y p m a s x u hp hp1 hs hcard hinj hx hu hr
  exact ⟨d,k,hd,hk,hkn,fun l hl hu' => (F l hl hu').forget⟩

end UniversalClique.Replica
