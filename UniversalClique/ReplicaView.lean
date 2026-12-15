module

public import UniversalClique.ReplicaAddress
public import UniversalClique.FiniteScore

/-!
# Views for the replica swaps in (7)

The first coordinate of a mark distinguishes the native data (false)
from the decoder data (true). A local view for a set S keeps zero
copies only at S, and hides decoder entries using every zero in S.
The competing view permits all zero copies and has the same exclusion.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

variable {I Ω Y : Type} [Fintype I] [DecidableEq I] {D : ℕ}

abbrev Marks (I Ω Y : Type) (D : ℕ) := Bool → Address I D → Ω → Y
abbrev Display (I Y : Type) (D : ℕ) := Bool → Address I D → Option Y

def Allowed (S : Finset I) (d : ℕ) (b : Bool) (a : Address I D) : Prop :=
  Old d a ∧ (b = true → ¬ S ⊆ zeros a)

def Local (S : Finset I) (d : ℕ) (b : Bool) (a : Address I D) : Prop :=
  Allowed S d b a ∧ zeros a ⊆ S

def display (m : Marks I Ω Y D) (P : Bool → Address I D → Prop) (z : Ω) : Display I Y D :=
  fun b a => if P b a then some (m b a z) else none

def small (m : Marks I Ω Y D) (S : Finset I) (d : ℕ) := display m (Local S d)

def rest (m : Marks I Ω Y D) (S : Finset I) (d : ℕ) := display m (Allowed S d)

def block (m : Marks I Ω Y D) (S : Finset I) (d : ℕ) :=
  display m (fun _ a => Old d a ∧ zeros a ⊆ S)

/-- All native data and every decoder entry not containing one of the
designated zero-copy sets. -/
def common {J : Type} (m : Marks I Ω Y D) (s : J → Finset I) (d : ℕ) :=
  display m (fun b a => ∀ i, Allowed (s i) d b a)

def Swaps (p : Ω → ℝ) (m : Marks I Ω Y D) : Prop :=
  ∀ S : Finset I, ∀ d : Fin D, ∃ σ : Equiv.Perm Ω,
    (∀ z, p (σ z) = p z) ∧ ∀ b a z, m b a (σ z) = m b (move S d a) z

variable (m : Marks I Ω Y D)

omit [Fintype I] [DecidableEq I] in
theorem display_eq {P : Bool → Address I D → Prop} {x y : Ω} :
    display m P x = display m P y ↔ ∀ b a, P b a → m b a x = m b a y := by
  constructor
  · intro h b a ha
    simpa only [display,ite_eq_left ha,Option.some.injEq] using congrFun (congrFun h b) a
  intro h
  funext b a
  by_cases ha : P b a
  · simp only [display,ite_eq_left ha,h b a ha]
  simp only [display,ite_eq_right ha]

omit [Fintype I] [DecidableEq I] in
theorem display_reads {P Q : Bool → Address I D → Prop} (h : ∀ b a, Q b a → P b a) :
    Reads (display m P) (display m Q) :=
  fun _ _ he => (display_eq m).mpr fun b a ha => (display_eq m).mp he b a (h b a ha)

omit [DecidableEq I] in
theorem small_mono (S : Finset I) {d e : ℕ} (h : d ≤ e) :
    Reads (small m S e) (small m S d) :=
  display_reads m fun _ _ hv => ⟨⟨old_mono h hv.1.1,hv.1.2⟩,hv.2⟩

omit [DecidableEq I] in
theorem small_in_block (S : Finset I) (d : ℕ) :
    Reads (block m S d) (small m S d) :=
  display_reads m fun _ _ hv => ⟨hv.1.1,hv.2⟩

omit [DecidableEq I] in
theorem rest_common {J : Type} (s : J → Finset I) (d : ℕ) (i : J) :
    Reads (rest m (s i) d) (common m s d) := display_reads m fun _ _ h => h i

omit [DecidableEq I] in
theorem rest_block {S T : Finset I} {d e : ℕ} (hne : ¬ S ⊆ T) (hle : e ≤ d) :
    Reads (rest m S d) (block m T e) :=
  display_reads m fun _ _ h => ⟨old_mono hle h.1,fun _ hs => hne (hs.trans h.2)⟩

variable (S : Finset I) (d : Fin D) (σ : Equiv.Perm Ω)
  (hm : ∀ b a z, m b a (σ z) = m b (move S d a) z)

include hm in
theorem block_fixed {e : ℕ} (hle : e ≤ d.val) (z : Ω) :
    block m S e (σ z) = block m S e z := by
  refine (display_eq m).mpr fun b a ha => ?_
  rw [hm,fix_move S d (old_mono hle ha.1) ha.2]

include hm in
theorem rest_exposed : Reads (small m S (d.val+1)) (rest m S d.val ∘ σ) := by
  intro x y h
  refine (display_eq m).mpr fun b a ha => ?_
  rw [hm,hm]
  apply (display_eq m).mp h
  refine ⟨⟨move_old S d ha.1,?_⟩,?_⟩
  · rw [move_zeros S d ha.1]
    exact fun hb hs => ha.2 hb (hs.trans inter_subset_left)
  rw [move_zeros S d ha.1]
  exact inter_subset_right

end UniversalClique.Replica
