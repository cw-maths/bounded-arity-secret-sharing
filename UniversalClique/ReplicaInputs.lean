module

public import UniversalClique.ReplicaSites

/-!
# Inputs to the site and pair kernels

The base contains all native entries and the decoder entries with
no zero copies. A pair kernel can use the two site outputs, together
with the part of the base using zero copies only at these two sites.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

variable {I Ω Y : Type} [Fintype I] {D : ℕ}

def base (m : Marks I Ω Y D) (k : ℕ) :=
  display m (fun b a => Old k a ∧ (b = true → zeros a = ∅))

abbrev SiteValue (I Y : Type) (d : ℕ) := Address I d → Option Y

abbrev PairInput (I Y : Type) (D d : ℕ) :=
  (I → Option (SiteValue I Y d)) × Display I Y D

def pairInput [DecidableEq I] (S : Finset I) (d : ℕ)
    (w : (I → SiteValue I Y d) × Display I Y D) : PairInput I Y D d :=
  ((fun i => if i ∈ S then some (w.1 i) else none),
    fun b a => if Old d a ∧ zeros a ⊆ S then w.2 b a else none)

variable (m : Marks I Ω Y D)

theorem rest_base (S : Finset I) (hS : S.Nonempty) (k : ℕ) :
    Reads (rest m S k) (base m k) := by
  refine display_reads m fun b a ha => ⟨ha.1,fun hb h => ?_⟩
  obtain ⟨i,hi⟩ := hS
  have hx := h hi
  rw [ha.2 hb] at hx
  exact notMem_empty i hx

theorem base_small (i : I) (k : ℕ) : Reads (base m k) (small m {i} k) := by
  refine display_reads m fun b a ha => ⟨ha.1.1,fun hb => ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact ha.1.2 hb (singleton_subset_iff.mpr ((mem_singleton.mp (ha.2 hj)) ▸ hj))

theorem pair_reads [DecidableEq I] (S : Finset I) (hS : S.card = 2)
    {d k : ℕ} (hd : d ≤ k) (hk : k ≤ D) :
    Reads (fun z => pairInput S d ((fun i => site m d i z), base m k z)) (small m S d) := by
  intro x y h
  apply (display_eq m).mpr
  intro b a ha
  have ht : Old d a ∧ zeros a ⊆ S := ⟨ha.1.1,ha.2⟩
  by_cases hb : b = true → zeros a = ∅
  · have hv : Old k a ∧ (b = true → zeros a = ∅) := ⟨old_mono hd ht.1,hb⟩
    have e := congrFun (congrFun (congrArg Prod.snd h) b) a
    simpa only [pairInput, base, display, ite_eq_left ht, ite_eq_left hv,
      Option.some.injEq] using e
  push Not at hb
  obtain ⟨rfl,hne⟩ := hb
  have hlt := card_lt_card (show zeros a ⊂ S from ⟨ht.2,ha.1.2 rfl⟩)
  have hpos := card_pos.mpr hne
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (zeros a).card = 1 by omega)
  have his : i ∈ S := ht.2 (hi.symm ▸ mem_singleton_self i)
  apply site_recovers m d i (hd.trans hk) a ht.1 hi x y
  simpa only [pairInput, ite_eq_left his, Option.some.injEq] using
    congrFun (congrArg Prod.fst h) i

end UniversalClique.Replica
