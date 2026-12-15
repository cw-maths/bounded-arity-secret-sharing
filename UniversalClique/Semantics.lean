module

public import UniversalClique.Scheme

/-!
# Alternative descriptions of the two semantic requirements

Both equivalences are for arbitrary discrete PMFs. Neither uses finite
alphabets, finite entropy, nor an assumption about how the dealer works.
-/

@[expose] public section

namespace UniversalClique

variable {Ω V : Type} (μ : PMF Ω) (secret : Ω → Bool) (view : Ω → V)

/-- Testing all events in a view is equivalent to equality of the two
joint masses for every view value, including off-support values. -/
theorem private_iff_atoms :
    Private μ secret view ↔ ∀ v : V,
      μ.map (fun w => (secret w, view w)) (false, v) =
      μ.map (fun w => (secret w, view w)) (true, v) := by
  classical
  constructor
  · intro h v
    simpa only [PMF.map_apply, Prod.mk.injEq, Bool.true_eq, decide_eq_true_eq] using
      h (fun x => decide (v = x))
  · intro h test
    let joint := μ.map (fun w => (secret w, view w))
    let project := fun z : Bool × V => (z.1, test z.2)
    have hm (b : Bool) :
        μ.map (fun w => (secret w, test (view w))) (b, true) =
        ∑' v : V, if test v = true then joint (b, v) else 0 := by
      change μ.map (project ∘ (fun w => (secret w, view w))) (b, true) = _
      rw [← PMF.map_comp, PMF.map_apply]
      let f := fun (x : Bool) (v : V) =>
        if b = x ∧ test v = true then joint (x, v) else 0
      trans ∑' p : Bool × V, f p.1 p.2
      · apply tsum_congr
        rintro ⟨x, v⟩
        simp [project, f, joint]
      rw [tsum_prod (f := f)]
      cases b <;> simp [tsum_fintype, f]
    rw [hm, hm]
    apply tsum_congr
    intro v
    simp only [joint, h v]

/-- A correct decoder exists precisely when no two supported deals with
the same view give opposite values to the secret. -/
theorem recovers_iff_support :
    Recovers μ secret view ↔ ∀ x ∈ μ.support, ∀ y ∈ μ.support,
      view x = view y → secret x = secret y := by
  classical
  constructor
  · rintro ⟨decode, h⟩ x hx y hy he
    exact (h x hx).symm.trans ((congrArg decode he).trans (h y hy))
  · intro h
    refine ⟨fun v => decide (∃ x ∈ μ.support, view x = v ∧ secret x = true), ?_⟩
    intro y hy
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, he, ht⟩
      exact (h y hy x hx he.symm).trans ht
    · exact fun ht => ⟨y, hy, rfl, ht⟩

/-- No view is simultaneously private and sufficient for decoding.
A private view value that occurs at all occurs with both bits. -/
theorem private_not_recovers (hp : Private μ secret view) : ¬ Recovers μ secret view := by
  intro hr
  obtain ⟨x, hx⟩ := μ.support_nonempty
  let obs := fun w => (secret w, view w)
  have hx' : obs x ∈ (μ.map obs).support :=
    (PMF.mem_support_map_iff obs μ _).mpr ⟨x, hx, rfl⟩
  have hpos : (!secret x, view x) ∈ (μ.map obs).support := by
    change μ.map obs (!secret x, view x) ≠ 0
    change μ.map obs (secret x, view x) ≠ 0 at hx'
    have he : μ.map obs (false, view x) = μ.map obs (true, view x) :=
      (private_iff_atoms μ secret view).mp hp (view x)
    cases h : secret x <;> simp [h, he] at hx' ⊢ <;> exact hx'
  obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff obs μ _).mp hpos
  have hs : secret y = secret x :=
    (recovers_iff_support μ secret view).mp hr y hy x hx (congrArg Prod.snd he)
  have ht : secret y = !secret x := congrArg Prod.fst he
  rw [hs] at ht
  cases h : secret x <;> simp [h] at ht

end UniversalClique
