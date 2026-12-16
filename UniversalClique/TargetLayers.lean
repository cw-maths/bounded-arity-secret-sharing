module

public import UniversalClique.DecoderLayers

/-!
# Decoder layers confined to a set of target roles

The hidden law may involve arbitrarily many other roles and any finite
alphabet of native marks. Only the target sets and the alphabets of
the decoder outputs enter the depth bound. The pair input keeps both
endpoint outputs, and only the part of the base with zero copies
confined to that pair.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

variable {I Ω Y J V A B : Type} [Fintype I] {D : ℕ}

def targetPairInput (a : V ↪ I) (S : Finset V) (d : ℕ)
    (w : (V → B) × Display I Y D) : (V → Option B) × Display I Y D :=
  ((fun i => if i ∈ S then some (w.1 i) else none),
    fun b t => if Old d t ∧ zeros t ⊆ S.map a then w.2 b t else none)

variable [Fintype V] [Fintype J] [Fintype A] [Fintype B] [Fintype Ω] [Fintype Y]

def WindowLaw (p : Ω → ℝ) (m : Marks I Ω Y D) (a : V ↪ I) (s : J → Finset V)
    (x : J → Ω → A) (u : V → Ω → B) (d k l : ℕ) (ε : ℝ) : Prop :=
  Sequential p (base m l) u x (fun i => siteInput (a i) k)
    (fun j => targetPairInput a (s j) d) ε

def PredictedWindow (ρ : Ω → ℝ) (p : Ω → ℝ) (m : Marks I Ω Y D) (a : V ↪ I) (s : J → Finset V)
    (x : J → Ω → A) (u : V → Ω → B) (d k l : ℕ) (ε : ℝ) : Prop :=
  Predicted ρ (fun i => small m {a i} k) (fun j => small m ((s j).map a) d)
    p (base m l) u x (fun i => siteInput (a i) k)
    (fun j => targetPairInput a (s j) d) ε

omit [Fintype V] [Fintype B] [Fintype Ω] [Fintype Y] in
private theorem target_rest (m : Marks I Ω Y D) (a : V ↪ I)
    (u : V → Ω → B) (S : Finset I) (hS : S.card = 2) {d k : ℕ} (hd : d ≤ k)
    (hu : ∀ i, Reads (block m {a i} d) (u i)) :
    Reads (rest m S k) (fun z => ((fun i => u i z),base m k z)) := by
  intro x y he
  refine Prod.ext (funext fun i => ?_) (rest_base m S (card_pos.mp (by omega)) k x y he)
  have hn : ¬ S ⊆ {a i} := by
    intro h
    have hh := card_le_card h
    rw [hS,card_singleton] at hh
    omega
  exact hu i x y (rest_block m hn hd x y he)

/-- Two energy estimates for the target outputs suffice, even when
the retained observations use all the ambient roles. -/
theorem predicted_window_of_energy [Nonempty A] [Nonempty B] (p : Ω → ℝ) (m : Marks I Ω Y D)
    (a : V ↪ I) (s : J → Finset V) (x : J → Ω → A) (u : V → Ω → B)
    {e d k : ℕ} (l : Fin D) (he : e ≤ d) (hd : d ≤ k) (hk : k ≤ l.val) (hp : ∀ z, 0 ≤ p z)
    (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (hcard : ∀ j, (s j).card = 2) (hinj : Function.Injective s)
    (hx : ∀ j, Reads (block m ((s j).map a) e) (x j))
    (hu : ∀ i, Reads (block m {a i} d) (u i))
    (hr : ∀ j, Reads (fun z => targetPairInput a (s j) d ((fun i => u i z),base m l.val z))
      (small m ((s j).map a) d))
    (ε δ η : ℝ) (ht : (Fintype.card (J → A) : ℝ) * (∑ _j : J, δ) / 2 ≤ ε / 2)
    (hv : (Fintype.card (V → B) : ℝ) * (∑ _i : V, η) / 2 ≤ ε / 2)
    (hpair : ∀ j b, Real.sqrt (energy p (atom (x j) b) (small m ((s j).map a) (l.val+1)) -
      energy p (atom (x j) b) (small m ((s j).map a) d)) ≤ δ)
    (hsite : ∀ i b, Real.sqrt (energy p (atom (u i) b) (small m {a i} (l.val+1)) -
      energy p (atom (u i) b) (small m {a i} k)) ≤ η) :
    PredictedWindow p p m a s x u d k l.val ε := by
  have ha (i j) (hne : i ≠ j) : ¬ (s i).map a ⊆ (s j).map a := by
    intro h
    exact hne (hinj (eq_of_subset_of_card_le (map_subset_map.mp h) (by rw [hcard,hcard])))
  have hb (i j : V) (hne : i ≠ j) : ¬ ({a i} : Finset I) ⊆ {a j} :=
    fun h => hne (a.injective (mem_singleton.mp (singleton_subset_iff.mp h)))
  have h₁ := (layer_tv p m (fun j => (s j).map a) x
    (fun z => ((fun i => u i z),base m l.val z)) l he (hd.trans hk) hp hp1 hs ha hx
    (fun j => target_rest m a u _ (by rw [card_map,hcard]) (hd.trans hk) hu) δ hpair).trans ht
  have h₂ := (layer_tv p m (fun i => {a i}) u (base m l.val) l hd hk hp hp1 hs hb hu
    (fun i => rest_base m _ (singleton_nonempty (a i)) l.val) η hsite).trans hv
  have hread (i : V) : Reads (fun z => siteInput (a i) k (base m l.val z))
      (small m {a i} k) := by
    intro z z' heq
    apply (display_eq m).mpr
    intro b t ht
    have ht' : Old l.val t ∧ (b = true → zeros t = ∅) := by
      refine ⟨old_mono hk ht.1.1,fun hh => eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j hj
      exact ht.1.2 hh (singleton_subset_iff.mpr ((mem_singleton.mp (ht.2 hj)) ▸ hj))
    simpa only [siteInput,ite_eq_left ht,base,display,ite_eq_left ht',Option.some.injEq] using
      congrFun (congrFun heq b) t
  have hh := predicted_of_layers p (base m l.val) u x
    (fun i => siteInput (a i) k) (fun j => targetPairInput a (s j) d)
    (fun i => small m {a i} k) (fun j => small m ((s j).map a) d)
    (ε/2) (ε/2) hp hread hr h₁ h₂
  simp only [add_halves] at hh
  exact hh
theorem window_of_energy [Nonempty A] [Nonempty B] (p : Ω → ℝ) (m : Marks I Ω Y D)
    (a : V ↪ I) (s : J → Finset V) (x : J → Ω → A) (u : V → Ω → B)
    {e d k : ℕ} (l : Fin D) (he : e ≤ d) (hd : d ≤ k) (hk : k ≤ l.val) (hp : ∀ z, 0 ≤ p z)
    (hp1 : ∑ z, p z = 1) (hs : Replica.Swaps p m)
    (hcard : ∀ j, (s j).card = 2) (hinj : Function.Injective s)
    (hx : ∀ j, Reads (block m ((s j).map a) e) (x j))
    (hu : ∀ i, Reads (block m {a i} d) (u i))
    (hr : ∀ j, Reads (fun z => targetPairInput a (s j) d ((fun i => u i z),base m l.val z))
      (small m ((s j).map a) d))
    (ε δ η : ℝ) (ht : (Fintype.card (J → A) : ℝ) * (∑ _j : J, δ) / 2 ≤ ε / 2)
    (hv : (Fintype.card (V → B) : ℝ) * (∑ _i : V, η) / 2 ≤ ε / 2)
    (hpair : ∀ j b, Real.sqrt (energy p (atom (x j) b) (small m ((s j).map a) (l.val+1)) -
      energy p (atom (x j) b) (small m ((s j).map a) d)) ≤ δ)
    (hsite : ∀ i b, Real.sqrt (energy p (atom (u i) b) (small m {a i} (l.val+1)) -
      energy p (atom (u i) b) (small m {a i} k)) ≤ η) :
    WindowLaw p m a s x u d k l.val ε := by
  exact (predicted_window_of_energy p m a s x u l he hd hk hp hp1 hs hcard hinj hx hu hr
    ε δ η ht hv hpair hsite).forget

end UniversalClique.Replica
