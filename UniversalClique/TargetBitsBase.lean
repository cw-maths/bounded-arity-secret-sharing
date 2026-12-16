module

public import UniversalClique.TargetBitsView

/-!
# Separate the native observations and the public decoder probes

The public probes use no zero copy at all. The common base of the
decoder estimate carries exactly those bits alongside the native
marks. The same description applies with zero copies restricted to a
specified set of endpoints.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Replica.TargetBits

open Finset FiniteScore
open scoped Classical

variable {V I W X Y : Type} [Fintype I] {D : ℕ} (a : V ↪ I) (dec : V → V → W → X → X → Bool)
  (native : W → (I → Option X) → Y)

theorem public_visible (S : Finset I) (d : ℕ) :
    VisibleInput S d (publicBits (D := D) a dec d) := by
  intro x y h
  refine public_recovers a dec (fun _ _ => ()) d x y fun t ht hz => ?_
  have he := (display_eq _).mp h true t ⟨ht,hz.symm ▸ empty_subset _⟩
  exact congrArg (fun b => marks a dec (fun _ _ => ()) true b.1 b.2) he

theorem native_reads (d : ℕ) :
    Reads (base (read (D := D) (marks a dec native)) d)
      (block (read (fun _ => native)) univ d) := by
  intro x y h
  refine (display_eq _).mpr fun _ t ht => ?_
  have hn := congrArg Prod.fst ((display_eq _).mp h false t ⟨ht.1,by simp⟩)
  exact Option.some.inj hn

/-- Public decoder probes together with the native block recover
the base, including marks with unused non-target addresses. -/
theorem base_recovers (d : ℕ) (hd : d ≤ D) :
    Reads (fun z => (publicBits a dec d z,block (read (fun _ => native)) univ d z))
      (base (read (D := D) (marks a dec native)) d) := by
  intro x y h
  apply (display_eq _).mpr
  intro b t ht
  cases b with
  | false =>
    have he := (display_eq _).mp (congrArg Prod.snd h) false t ⟨ht.1,subset_univ _⟩
    exact Prod.ext (congrArg some he) rfl
  | true =>
    have he := ht.2 rfl
    exact mark_recovers a dec native d hd t ht.1 (by simp [he]) x y
      (congrArg Prod.fst h) (by simp [he])

/-- Restricting a native block to S suffices to restore any
corresponding base entry using no zero copies outside S. -/
theorem local_recovers (S : Finset I) (k : ℕ) (hk : k ≤ D) (x y : Space I W X D)
    (hp : publicBits a dec k x = publicBits a dec k y)
    (hn : block (read (fun _ => native)) S k x = block (read (fun _ => native)) S k y)
    (b : Bool) (t : Address I D) (ht : zeros t ⊆ S) :
    base (read (marks a dec native)) k x b t = base (read (marks a dec native)) k y b t := by
  let ok := Old k t ∧ (b = true → zeros t = ∅)
  by_cases ho : ok
  · unfold ok at ho
    simp only [base,display,ite_eq_left ho,Option.some.injEq]
    cases b with
    | false =>
      have he := (display_eq _).mp hn false t ⟨ho.1,ht⟩
      exact Prod.ext (congrArg some he) rfl
    | true =>
      have he := ho.2 rfl
      exact mark_recovers a dec native k hk t ho.1 (by simp [he]) x y hp (by simp [he])
  unfold ok at ho
  simp only [base,display,ite_eq_right ho]

theorem site_input_recovers (i : V) (k : ℕ) (hk : k ≤ D) :
    Reads (fun z => (publicBits a dec k z,block (read (fun _ => native)) {a i} k z))
      (fun z => siteInput (a i) k (base (read (D := D) (marks a dec native)) k z)) := by
  intro x y h
  funext b t
  simp only [siteInput]
  split
  · next ht =>
      exact local_recovers a dec native _ _ hk x y
        (congrArg Prod.fst h) (congrArg Prod.snd h) b t ht.2
  rfl

theorem pair_input_recovers (S : Finset V) (d k : ℕ) (hk : k ≤ D)
    (x y : Space I W X D) (hp : publicBits a dec k x = publicBits a dec k y)
    (hn : block (read (fun _ => native)) (S.map a) k x =
      block (read (fun _ => native)) (S.map a) k y)
    (u v : V → Site V d) (hu : ∀ i ∈ S, u i = v i) :
    targetPairInput a S d (u,base (read (marks a dec native)) k x) =
      targetPairInput a S d (v,base (read (marks a dec native)) k y) := by
  refine Prod.ext ?_ ?_
  · funext i
    by_cases hi : i ∈ S <;> simp [targetPairInput,hi,hu]
  funext b t
  simp only [targetPairInput]
  split
  · next ht => exact local_recovers a dec native _ _ hk x y hp hn b t ht.2
  rfl

end UniversalClique.Replica.TargetBits
