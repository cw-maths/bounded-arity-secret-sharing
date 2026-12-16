module

public import UniversalClique.DecoderVersions
public import UniversalClique.TargetBitsBase
public import UniversalClique.TargetBitsRecode
public import UniversalClique.TargetWindow

/-!
# An explicit local form of the target decoder estimate

The retained observations are public decoder probes through k and the
native block through l. A site kernel sees only the public bits and the
part of the native block through k whose zero copies are confined to
that site. A pair kernel sees the same kinds of data for the pair
through d and the two generated site outputs. In particular neither
kernel can use a zero key of an outsider.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

variable {V I W X Y J : Type} [Fintype I] {D : ℕ}

def restrictNative (S : Finset I) (d : ℕ) (w : Display I Y D) : Display I Y D :=
  fun b t => if Old d t ∧ zeros t ⊆ S then w b t else none

def restrictPublic {k : ℕ} (d : ℕ) (w : Public V k) : Public V d :=
  fun i j r s => if h : d ≤ k then w i j (Fin.castLE h r) (Fin.castLE h s) else none

def localSite (a : V ↪ I) (k : ℕ) (i : V) (w : Public V k × Display I Y D) :=
  (w.1,restrictNative {a i} k w.2)

def localPair (a : V ↪ I) (d k : ℕ) (S : Finset V)
    (w : (V → Site V d) × Public V k × Display I Y D) :=
  (restrictPublic d w.2.1,restrictNative (S.map a) d w.2.2,
    fun i => if i ∈ S then some (w.1 i) else none)

variable (a : V ↪ I) (dec : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

theorem restrict_native_eq {d l : ℕ} (hdl : d ≤ l) (S : Finset I) (z : Space I W X D) :
    restrictNative S d (block (read (fun _ => native)) univ l z) =
      block (read (fun _ => native)) S d z := by
  funext b t
  by_cases h : Old d t ∧ zeros t ⊆ S
  · have h' : Old l t ∧ zeros t ⊆ univ := ⟨old_mono hdl h.1,subset_univ _⟩
    simp only [restrictNative,block,display,ite_eq_left h,ite_eq_left h']
  simp only [restrictNative,block,display,ite_eq_right h]

omit [Fintype I] in
theorem restrict_public_eq {d k : ℕ} (hd : d ≤ k) (hk : k ≤ D) (z : Space I W X D) :
    restrictPublic d (publicBits a dec k z) = publicBits a dec d z := by
  funext i j r s
  simp only [restrictPublic,publicBits,dite_eq_left hd,dite_eq_left hk,dite_eq_left (hd.trans hk)]
  rfl

private theorem base_entry {Ω : Type} (m : Marks I Ω Y D) {d l : ℕ} (hdl : d ≤ l)
    (z : Ω) (b : Bool) (t : Address I D) (ht : Old d t) :
    base m l z b t = base m d z b t := by
  simp only [base,display,old_mono hdl ht,ht,true_and]

private theorem shift_site {Ω : Type} (m : Marks I Ω Y D) {k l : ℕ} (hkl : k ≤ l)
    (i : V) (z : Ω) :
    siteInput (a i) k (base m l z) = siteInput (a i) k (base m k z) := by
  funext b t
  simp only [siteInput]
  split
  · next ht => exact base_entry m hkl z b t ht.1.1
  rfl

private theorem shift_pair {Ω : Type} (m : Marks I Ω Y D) {d l : ℕ} (hdl : d ≤ l)
    (S : Finset V) (u : V → Site V d) (z : Ω) :
    targetPairInput a S d (u,base m l z) = targetPairInput a S d (u,base m d z) := by
  refine Prod.ext rfl ?_
  funext b t
  simp only [targetPairInput]
  split
  · next ht => exact base_entry m hdl z b t ht.1
  rfl

variable [Fintype V] [Fintype J] [Fintype W] [Fintype X] [Fintype Y]

set_option synthInstance.maxSize 1024 in
def LocalLaw (p : Space I W X D → ℝ) (a : V ↪ I) (dec : V → V → W → X → X → Bool)
    (native : W → (I → Option X) → Y) (s : J → Finset V) (x : J → Space I W X D → Bool)
    (d k l : ℕ) (ε : ℝ) : Prop :=
  Sequential p (fun z => (publicBits a dec k z,block (read (fun _ => native)) univ l z))
    (site a dec d) x (localSite a k) (fun j => localPair a d k (s j)) ε

set_option synthInstance.maxSize 1024 in
theorem recode_predictions (ρ p : Space I W X D → ℝ) (s : J → Finset V)
    (x : J → Space I W X D → Bool) {d k l : ℕ} {ε : ℝ} (hd : d ≤ k) (hk : k ≤ l)
    (hl : l ≤ D)
    (h : PredictedWindow ρ p (read (marks a dec native)) a s x (site a dec d) d k l ε) :
    Predicted ρ (fun i => small (read (marks a dec native)) {a i} k)
      (fun j => small (read (marks a dec native)) ((s j).map a) d)
      p (fun z => (publicBits a dec k z,block (read (fun _ => native)) univ l z))
      (site a dec d) x (localSite a k) (fun j => localPair a d k (s j)) ε := by
  let m := read (D := D) (marks a dec native)
  refine predicted_recode p (base m l) _ (site a dec d) x (fun i => siteInput (a i) k)
    (fun j => targetPairInput a (s j) d) _ _ h ?_ ?_ ?_
  · intro z w he
    exact Prod.ext (public_reads a dec native k z w (base_refines m hk z w he))
      (native_reads a dec native l z w he)
  · intro i z w he
    simp only [localSite,restrict_native_eq native hk] at he
    simp only [shift_site a m hk]
    exact site_input_recovers a dec native i k (hk.trans hl) z w he
  intro j z w he
  simp only [localPair,restrict_native_eq native (hd.trans hk),
    restrict_public_eq a dec hd (hk.trans hl),Prod.mk.injEq] at he
  simp only [shift_pair a m (hd.trans hk)]
  refine pair_input_recovers a dec native _ d d (hd.trans (hk.trans hl)) _ _ he.1 he.2.1 _ _ ?_
  intro i hi
  simpa only [ite_eq_left hi,Option.some.injEq] using congrFun he.2.2 i
set_option synthInstance.maxSize 1024 in
theorem local_of_window (p : Space I W X D → ℝ) (s : J → Finset V)
    (x : J → Space I W X D → Bool) {d k l : ℕ} {ε : ℝ} (hd : d ≤ k) (hk : k ≤ l)
    (hl : l ≤ D)
    (h : WindowLaw p (read (marks a dec native)) a s x (site a dec d) d k l ε) :
    LocalLaw p a dec native s x d k l ε := by
  obtain ⟨F,G,hF,hF1,hG,hG1,he⟩ := h
  exact (recode_predictions a dec native (fun _ => 0) p s x hd hk hl
    ⟨F,G,hF,hF1,hG,hG1,fun _ _ hz => (lt_irrefl _ hz).elim,
      fun _ _ hz => (lt_irrefl _ hz).elim,he⟩).forget

end UniversalClique.Replica.TargetBits
