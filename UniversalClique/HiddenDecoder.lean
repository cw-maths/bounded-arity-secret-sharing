module

public import UniversalClique.HiddenWindow
public import UniversalClique.TargetWindow

/-!
# Local decoder kernels under a hidden change of law

A visible density factor can use the whole native display. The other
factor can depend on the latent message and the actual outside keys.
The kernels still have their original local inputs. The search bound
does not involve the number of ambient roles or the native alphabet.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore RelativeEntropy MergeUpper
open scoped Classical

private theorem full_refines {I Ω Y : Type} [Fintype I] {D d k : ℕ}
    (m : Marks I Ω Y D) (S : Finset I) (h : d ≤ k) :
    Reads (block m univ k) (block m S d) :=
  display_reads _ fun _ _ ha => ⟨old_mono h ha.1,subset_univ _⟩

theorem predicted_hidden_decoder (V J A : Type) [Fintype V] [Fintype J] [Fintype A] [Nonempty A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] [∀ d, Nonempty (B d)]
    (e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (jump : ℕ → ℕ) (hjump : ∀ j, j < jump j) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I]
      [Fintype W] [Fintype X] [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ)
      (f : Bool → W → (I → Option X) → Y) (S : Finset I)
      (R L q : Space I W X D → ℝ) (a : V ↪ I) (s : J → Finset V)
      (x : J → Space I W X D → A) (u : ∀ d, V → Space I W X D → B d),
      let m := read (D := D) f
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → Ignores f S → VisibleInput S e R →
      Reads (base m e) L → (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, |L z| ≤ C) →
      (∑ z, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block m ((s j).map a) e) (x j)) →
      (∀ d i, Reads (block m {a i} d) (u d i)) →
      (∀ j d k, e ≤ d → d ≤ k → k ≤ D →
        Reads (fun z => targetPairInput a (s j) d ((fun i => u d i z),base m k z))
          (small m ((s j).map a) d)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ jump k ≤ N ∧ ∀ l, k ≤ l → l < jump k →
        PredictedWindow (product r p) q m a s x (u d) d k l ε := by
  let δ := ε / 3 / C
  have hδ : 0 < δ := by unfold δ; positivity
  choose next hn get using fun j => predicted_target_window V J A B j δ hδ jump hjump
  obtain ⟨N,hN,H⟩ := hidden_window e next hn δ hδ
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p f S R L q a s x u m hr hr1 hp hp1 hf hR hL hu hb
    hq hcard hinj hx ho hi
  let ρ := product (D := D) r p
  have hρ : ∀ z, 0 ≤ ρ z := product_nn r p hr hp
  have hρ1 : ∑ z, ρ z = 1 := product_sum r p hr1 hp1
  obtain ⟨j,hej,hj,hen⟩ := H _ _ ρ R (block m S) hρ hρ1 hu
    (fun _ => block_refines _ _ (Nat.le_succ _))
  obtain ⟨d,k,hjd,hdk,hk,hs⟩ := get j D (hj.trans hD) I _ Y ρ m a s x u
    hρ hρ1 (product_swap (D := D) r p f) hcard hinj
    (fun i z z' he => hx i _ _ (block_refines m _ hej _ _ he)) ho
    (fun i _ _ hd => hi i _ _ (hej.trans hd))
  refine ⟨d,k,hej.trans hjd,hdk,hk.trans hj,?_⟩
  intro l hkl hl
  have hln := (hl.trans_le hk).trans_le hj
  have hek := hej.trans (hjd.trans (hdk.trans hkl))
  let v := fun z => ((fun i => x i z),(fun i => u d i z),base m l z)
  have hv : Reads (block m univ l) v := by
    intro z z' hz
    exact Prod.ext (funext fun i => hx i _ _ (full_refines m _ hek _ _ hz))
      (Prod.ext (funext fun i => ho d i _ _ (full_refines m _ (hdk.trans hkl) _ _ hz))
        (full_base m l _ _ hz))
  obtain ⟨w,hw,hw',ht⟩ := project_weight r p f S R L q (base m l) v
    ⟨l,hln.trans_le hD⟩ hr hr1 hp hp1 hek hR
    (fun z z' he => hL _ _ (base_refines m hek _ _ he))
    (block_in_base f S hf l) (full_base m l) hv hb hC.le hu hq
    (hen l (hjd.trans (hdk.trans hkl)) (hl.trans_le hk))
  have h := predicted_tilt ρ (base m l) (u d) x (fun i => siteInput (a i) k)
    (fun i => targetPairInput a (s i) d) q w δ _ C (hs l hkl hl) hw hw' hC.le ht
  have hmul : C * δ = ε / 3 := mul_div_cancel₀ _ hC.ne'
  rw [hmul] at h
  have heq : ε / 3 + 2 * (ε / 3 / 2 + ε / 3 / 2) = ε := by ring
  rw [heq] at h
  exact h
theorem hidden_decoder (V J A : Type) [Fintype V] [Fintype J] [Fintype A] [Nonempty A]
    (B : ℕ → Type) [∀ d, Fintype (B d)] [∀ d, Nonempty (B d)]
    (e : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (jump : ℕ → ℕ) (hjump : ∀ j, j < jump j) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (I W X Y : Type) [Fintype I]
      [Fintype W] [Fintype X] [Fintype Y] (r : W → ℝ) (p : W → I → X → ℝ)
      (f : Bool → W → (I → Option X) → Y) (S : Finset I)
      (R L q : Space I W X D → ℝ) (a : V ↪ I) (s : J → Finset V)
      (x : J → Space I W X D → A) (u : ∀ d, V → Space I W X D → B d),
      let m := read (D := D) f
      (∀ w, 0 ≤ r w) → (∑ w, r w = 1) → (∀ w i y, 0 ≤ p w i y) →
      (∀ w i, ∑ y, p w i y = 1) → Ignores f S → VisibleInput S e R →
      Reads (base m e) L → (∀ z, 0 ≤ R z ∧ R z ≤ 1) → (∀ z, |L z| ≤ C) →
      (∑ z, |q z - product r p z * (L z * R z)|) ≤ ε/3 →
      (∀ j, (s j).card = 2) → Function.Injective s →
      (∀ j, Reads (block m ((s j).map a) e) (x j)) →
      (∀ d i, Reads (block m {a i} d) (u d i)) →
      (∀ j d k, e ≤ d → d ≤ k → k ≤ D →
        Reads (fun z => targetPairInput a (s j) d ((fun i => u d i z),base m k z))
          (small m ((s j).map a) d)) →
      ∃ d k : ℕ, e ≤ d ∧ d ≤ k ∧ jump k ≤ N ∧ ∀ l, k ≤ l → l < jump k →
        WindowLaw q m a s x (u d) d k l ε := by
  obtain ⟨N,hN,H⟩ := predicted_hidden_decoder V J A B e C ε hC hε jump hjump
  refine ⟨N,hN,?_⟩
  intro D hD I W X Y _ _ _ _ r p f S R L q a s x u m hr hr1 hp hp1 hf hR hL hu hb
    hq hcard hinj hx ho hi
  obtain ⟨d,k,hd,hk,hkn,F⟩ := H D hD I W X Y r p f S R L q a s x u hr hr1 hp hp1
    hf hR hL hu hb hq hcard hinj hx ho hi
  exact ⟨d,k,hd,hk,hkn,fun l hl hu' => (F l hl hu').forget⟩

end UniversalClique.Replica
