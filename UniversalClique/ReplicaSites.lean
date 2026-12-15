module

public import UniversalClique.ReplicaFactor

/-!
# The decoder record at one site

A local decoder record keeps precisely the marks with a zero copy at
that site alone. Its alphabet uses the selected depth d rather than
the full number D of positive copies in the ambient experiment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica

open Finset FiniteScore
open scoped Classical

variable {I Ω Y : Type} {D : ℕ}

/-- Regard an address of depth d as an address of the full experiment. -/
def liftAddress {d : ℕ} (hd : d ≤ D) (a : Address I d) : Address I D :=
  fun i => (a i).map (Option.map (Fin.castLE hd))

theorem lift_old {d : ℕ} (hd : d ≤ D) (a : Address I d) : Old d (liftAddress hd a) := by
  intro i r hr
  cases hi : a i with
  | none => simp [liftAddress,hi] at hr
  | some c =>
    cases c with
    | none => simp [liftAddress,hi] at hr
    | some s =>
      have he : Fin.castLE hd s = r := by simpa [liftAddress,hi] using hr
      exact he ▸ (show (Fin.castLE hd s).val < d from s.isLt)

theorem lift_old_onto {d : ℕ} (hd : d ≤ D) (a : Address I D) (ha : Old d a) :
    ∃ b : Address I d, liftAddress hd b = a := by
  have h (i : I) : ∃ c : Option (Option (Fin d)),
      c.map (Option.map (Fin.castLE hd)) = a i := by
    cases hi : a i with
    | none => exact ⟨none,rfl⟩
    | some c =>
      cases c with
      | none => exact ⟨some none,rfl⟩
      | some s => exact ⟨some (some ⟨s.val,ha i s hi⟩),rfl⟩
  exact ⟨fun i => (h i).choose,funext fun i => (h i).choose_spec⟩

variable [Fintype I] (m : Marks I Ω Y D) (d : ℕ) (i : I)

def site (z : Ω) (b : Address I d) : Option Y :=
  if hd : d ≤ D then
    if zeros (liftAddress hd b) = {i} then some (m true (liftAddress hd b) z) else none
  else none

theorem site_reads : Reads (block m {i} d) (site m d i) := by
  intro x y h
  funext b
  by_cases hd : d ≤ D
  · by_cases hz : zeros (liftAddress hd b) = {i}
    · have he := (display_eq m).mp h true (liftAddress hd b) ⟨lift_old hd b,hz.le⟩
      simp only [site, dite_eq_left hd, ite_eq_left hz, he]
    simp only [site, dite_eq_left hd, ite_eq_right hz]
  simp only [site, dite_eq_right hd]

theorem site_recovers (hd : d ≤ D) (a : Address I D) (ha : Old d a)
    (hz : zeros a = {i}) (x y : Ω) (he : site m d i x = site m d i y) :
    m true a x = m true a y := by
  obtain ⟨b,hb⟩ := lift_old_onto hd a ha
  simpa only [site,dite_eq_left hd,hb,ite_eq_left hz,Option.some.injEq] using congrFun he b

end UniversalClique.Replica
