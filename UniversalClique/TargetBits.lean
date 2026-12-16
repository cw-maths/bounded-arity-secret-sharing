module

public import UniversalClique.HiddenTilt
public import UniversalClique.TargetLayers

/-!
# Public, site and pair bits from one collection of target decoders

Use the same decoder at every choice of replicas. Positive-positive
outputs are public probes. At target i retain both orders of evaluation
against each positive copy at each other target. The alphabet of that
record depends only on the targets and the chosen depth.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

abbrev Site (V : Type) (d : ℕ) := V → Fin d → Option (Bool × Bool)

abbrev Public (V : Type) (d : ℕ) := V → V → Fin d → Fin d → Option Bool

abbrev Mark (V Y : Type) := Option Y × (V → V → Option Bool)

variable {V I W X Y : Type} {D : ℕ} (a : V ↪ I) (dec : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

def marks (b : Bool) (w : W) (u : I → Option X) : Mark V Y :=
  if b then (none,fun i j =>
    if i = j then none
    else (u (a i)).bind (fun x => (u (a j)).map (dec i j w x)))
  else (some (native w u),fun _ _ => none)

def pair (i j : V) (z : Space I W X D) : Bool :=
  dec i j z.1 (z.2 (a i) none) (z.2 (a j) none)

def site (d : ℕ) (i : V) (z : Space I W X D) : Site V d :=
  fun j r =>
    if h : d ≤ D then
      if i = j then none else
        let x := z.2 (a i) none
        let y := z.2 (a j) (some (Fin.castLE h r))
        some (dec i j z.1 x y,dec j i z.1 y x)
    else none

def publicBits (d : ℕ) (z : Space I W X D) : Public V d :=
  fun i j r s =>
    if h : d ≤ D then
      if i = j then none else
        some (dec i j z.1 (z.2 (a i) (some (Fin.castLE h r)))
          (z.2 (a j) (some (Fin.castLE h s))))
    else none

theorem ignores (S : Finset I) (ha : ∀ i, a i ∉ S) : Ignores (marks a dec native) S := by
  intro w u v h
  refine Prod.ext rfl ?_
  funext i j
  simp only [marks,ite_true,h (a i) (ha i),h (a j) (ha j)]

variable [Fintype I]

private def addr (i j : V) (r s : Option (Fin D)) : Address I D :=
  fun b => if b = a i then some r else if b = a j then some s else none

omit [Fintype I] in
private theorem addr_old (i j : V) (r s : Option (Fin D)) (d : ℕ)
    (hr : ∀ t, r = some t → t.val < d) (hs : ∀ t, s = some t → t.val < d) :
    Old d (addr a i j r s) := by
  intro b t ht
  unfold addr at ht
  split at ht
  · exact hr t (Option.some.inj ht)
  split at ht
  · exact hs t (Option.some.inj ht)
  cases ht

private theorem addr_zeros (i j : V) (r s : Option (Fin D)) (S : Finset I)
    (hr : r = none → a i ∈ S) (hs : s = none → a j ∈ S) :
    zeros (addr a i j r s) ⊆ S := by
  intro b hb
  rw [mem_zeros,addr] at hb
  split at hb
  · next e => exact e.symm ▸ hr (Option.some.inj hb)
  split at hb
  · next e => exact e.symm ▸ hs (Option.some.inj hb)
  cases hb

omit [Fintype I] in
private theorem addr_value (i j : V) (hne : i ≠ j) (r s : Option (Fin D))
    (z : Space I W X D) :
    (read (marks a dec native) true (addr a i j r s) z).2 i j =
      some (dec i j z.1 (z.2 (a i) r) (z.2 (a j) s)) := by
  simp [read,marks,addr,hne,Ne.symm hne]

omit [Fintype I] in
private theorem bit_eq (i j : V) (hne : i ≠ j) (r s : Option (Fin D))
    (x y : Space I W X D)
    (h : read (marks a dec native) true (addr a i j r s) x =
      read (marks a dec native) true (addr a i j r s) y) :
    dec i j x.1 (x.2 (a i) r) (x.2 (a j) s) =
      dec i j y.1 (y.2 (a i) r) (y.2 (a j) s) := by
  apply Option.some.inj
  rw [← addr_value a dec native i j hne r s x,h,addr_value a dec native i j hne r s y]

theorem pair_reads (S : Finset V) (i j : V) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (e : ℕ) :
    Reads (block (read (D := D) (marks a dec native)) (S.map a) e) (pair a dec i j) := by
  intro x y h
  refine bit_eq a dec native i j hne none none x y ((display_eq _).mp h true _ ?_)
  exact ⟨addr_old _ _ _ _ _ _ (by simp) (by simp),
    addr_zeros _ _ _ _ _ _ (fun _ => mem_map.mpr ⟨i,hi,rfl⟩) (fun _ => mem_map.mpr ⟨j,hj,rfl⟩)⟩

theorem site_reads (d : ℕ) (i : V) :
    Reads (block (read (D := D) (marks a dec native)) {a i} d) (site a dec d i) := by
  intro x y h
  funext j r
  by_cases hd : d ≤ D
  · by_cases hne : i = j
    · simp [site,hne,hd]
    let t := Fin.castLE hd r
    have ht : ∀ u, some t = some u → u.val < d := fun _ e => (Option.some.inj e) ▸ r.isLt
    have h₁ := bit_eq a dec native i j hne none (some t) x y ((display_eq _).mp h true _
      ⟨addr_old _ _ _ _ _ _ (by simp) ht,addr_zeros _ _ _ _ _ _ (by simp) (by simp)⟩)
    have h₂ := bit_eq a dec native j i (Ne.symm hne) (some t) none x y ((display_eq _).mp h true _
      ⟨addr_old _ _ _ _ _ _ ht (by simp),addr_zeros _ _ _ _ _ _ (by simp) (by simp)⟩)
    simp only [site,dite_eq_left hd,ite_eq_right hne]
    exact congrArg some (Prod.ext h₁ h₂)
  simp [site,hd]

theorem public_recovers (d : ℕ) (x y : Space I W X D)
    (h : ∀ t, Old d t → zeros t = ∅ →
      read (marks a dec native) true t x = read (marks a dec native) true t y) :
    publicBits a dec d x = publicBits a dec d y := by
  funext i j r s
  by_cases hd : d ≤ D
  · by_cases hne : i = j
    · simp [publicBits,hne,hd]
    simp only [publicBits,dite_eq_left hd,ite_eq_right hne,Option.some.injEq]
    refine bit_eq a dec native i j hne _ _ x y (h _ ?_ ?_)
    refine addr_old _ _ _ _ _ _ ?_ ?_
    · simp [r.isLt]
    · simp [s.isLt]
    exact subset_empty.mp (addr_zeros _ _ _ _ _ _ (by simp) (by simp))
  simp [publicBits,hd]

theorem public_reads (d : ℕ) :
    Reads (base (read (D := D) (marks a dec native)) d) (publicBits a dec d) := by
  intro x y h
  refine public_recovers a dec native d x y fun t ht hz => ?_
  exact (display_eq _).mp h true t ⟨ht,fun _ => hz⟩

end UniversalClique.Replica.TargetBits
