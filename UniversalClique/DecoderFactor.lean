module

public import UniversalClique.DecoderLayers

/-!
# Joint approximation of the site and pair decoder outputs

The probe budget is chosen before the hidden state space, the key
alphabet and the law. The approximation keeps the entire native display
through the selected depth, including entries involving non-target roles.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

variable (I J Y A : Type) [Fintype I] [Fintype J] [Fintype Y] [Fintype A] [Nonempty A]
  (e : ℕ) (ε : ℝ) (hε : 0 < ε)

include hε

theorem decoder_factor :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : Marks I Ω Y D) (s : J → Finset I) (x : J → Ω → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Replica.Swaps p m →
      (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block m (s j) e) (x j)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ k < N ∧ DecoderLaw p m s x d k ε := by
  have hhalf : 0 < ε/2 := half_pos hε
  obtain ⟨δ,hδ,ht⟩ := tv_tolerance J A (ε/2) hhalf
  let B (d : ℕ) := SiteValue I Y (e+d)
  choose η hη hu using fun d => tv_tolerance I (B d) (ε/2) hhalf
  obtain ⟨N,hN,H⟩ := nested_atoms J I A B δ hδ η hη
  refine ⟨e+N,by omega,?_⟩
  intro D hD Ω _ p m s x hp hp1 hs hcard hinj hx
  obtain ⟨d,k,hd,hk,hpair,hsite⟩ := H Ω _ _ p x (fun d => site m (e+d))
    (fun j t => small m (s j) (e+t)) (fun i t => small m {i} (e+t)) hp hp1
    (fun _ _ => small_mono m _ (Nat.le_succ _)) (fun _ _ => small_mono m _ (Nat.le_succ _))
  have hdk : e+d ≤ e+k := Nat.add_le_add_left hd _
  have hkn : e+k < e+N := Nat.add_lt_add_left hk _
  exact ⟨e+d,e+k,Nat.le_add_right _ _,hdk,hkn,
    decoder_of_energy p m s x ⟨e+k,hkn.trans_le hD⟩ (Nat.le_add_right _ _) hdk
      hp hp1 hs hcard hinj hx ε δ (η d) ht (hu d) hpair hsite⟩

/-- Sample the reference replicas independently conditional on W. A mark
can be a native score or a decoder output. The final pair tests may be
any functions of the corresponding blocks through the initial depth e. -/
theorem product_decoder :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (W X : Type) [Fintype W] [Fintype X]
      (r : W → ℝ) (p : W → I → X → ℝ) (f : Bool → W → (I → Option X) → Y)
      (s : J → Finset I) (x : J → Space I W X D → A),
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i a, 0 ≤ p w i a) →
      (∀ w i, ∑ a, p w i a = 1) → (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block (read f) (s j) e) (x j)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ k < N ∧ DecoderLaw (product r p) (read f) s x d k ε := by
  obtain ⟨N,hN,H⟩ := decoder_factor I J Y A e ε hε
  refine ⟨N,hN,?_⟩
  intro D hD W X _ _ r p f s x hr hr1 hp hp1
  exact H D hD _ (product r p) (read f) s x (product_nn r p hr hp)
    (product_sum r p hr1 hp1) (product_swap r p f)

end UniversalClique.Replica
