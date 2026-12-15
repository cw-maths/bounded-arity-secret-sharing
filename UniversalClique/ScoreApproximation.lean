module

public import UniversalClique.ScoreExperiment
public import UniversalClique.ScoreParameters
public import UniversalClique.ScoreRounding
public import UniversalClique.RoundedGain

/-!
# A uniform finite substitute for the measurability conclusion of (6)

For a fixed block size, accuracy and information budgets, fix a finite
role set and a single rounding function before choosing the experiment.
A native likelihood can then be approximated in reference L¹ using only
rounded scores with at most two ordinary roles from that block.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.FiniteScore

open Finset

/-- The alphabet, rounding map, number of ordinary roles and number of
synthetic layers are independent of the sample space and both laws. -/
theorem approximate (t : ℕ) (ht : 3 ≤ t) (C M ε : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ (n D : ℕ) (L : Finset ℝ) (r : ℝ → ℝ),
      t ≤ n ∧ 0 < D ∧ (∀ x, 0 ≤ x → r x ∈ L) ∧
      ∀ (Ω : Type) [Fintype Ω] (p q : Ω → ℝ) (ℓ : Finset (Role n D) → Ω → ℝ),
        Experiment t C M p q ℓ → ∀ B : Finset (Fin n), B.card = t →
          ∃ f : Ω → ℝ, Reads (view (rounded r ℓ) B D) f ∧
            (∑ z, p z * |ℓ (native D B) z - f z|) ≤ ε := by
  obtain ⟨K,δ,hK,hδ,hacc⟩ := choose_threshold M ε hM hε
  obtain ⟨L,r,hr⟩ := choose_rounding K (δ/4) hK (by positivity)
  obtain ⟨n,S,c,hpack,hc,hc',hlarge⟩ := choose_packing t ht C (δ/2) hC (by positivity)
  obtain ⟨D,hD,hd⟩ := length S.card
  have hn : t ≤ n := by
    have hs : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at hlarge
      simp only [card_empty,Nat.cast_zero,zero_mul] at hlarge
      linarith [mul_nonneg hC (sq_nonneg (n : ℝ))]
    obtain ⟨U,hu⟩ := hs
    rw [← hpack.1 U hu]
    simpa using U.card_le_univ
  refine ⟨n,D,L,r,hn,hD,fun x hx => (hr x hx).1,?_⟩
  intro Ω _ p q ℓ a B hb
  let X := fun U => rounded r ℓ (native D U)
  let H := view (rounded r ℓ)
  let E := fun U d => energy p (X U) (H U d)
  have hx (U) (_ : U ∈ S) (z : Ω) : 0 ≤ X U z ∧ X U z ≤ 1 := by
    have e := hr _ (a.nonneg (native D U) z)
    exact ⟨e.2.1,e.2.2.1⟩
  have hmono (U d) : Reads (H U (d+1)) (H U d) :=
    view_mono _ (Nat.le_succ d)
  obtain ⟨d,he⟩ := hd _ S E rfl (energy_bounds p X H S a.p_nonneg a.p_sum hx)
    (fun U _ => energy_mono p X H a.p_nonneg hmono U)
  obtain ⟨U,hu,hlow⟩ : ∃ U ∈ S, (∑ z, q z * residual p X H U d.val z) < δ/2 := by
    by_contra! hall
    have hm := packed_gain p X H S q d.val hc hc' a.p_nonneg a.p_sum a.q_nonneg
      a.q_sum a.dom hx hmono (score_swaps _ (a.round_symm r) hpack d) he hall
    linarith [a.cost]
  have htU := hpack.1 U hu
  let Y := ℓ (native D U)
  have ha (z) : |clip K Y z - X U z| ≤ δ/4 := (hr _ (a.nonneg (native D U) z)).2.2.2
  have hg := rounded_gain p q Y (X U) (H U d.val) K (δ/4) a.p_nonneg a.p_sum
    (a.nonneg _) (a.norm U htU) hK (by positivity) (hx U hu) ha (a.round_proj r U htU d)
  have hsm : (∑ z, p z * (clip K Y z - pred p (clip K Y) (H U d.val) z)^2) ≤ δ := by
    unfold residual at hlow
    linarith only [hlow,hg]
  refine transport r a.symm (htU.trans hb.symm) d (fun z => K * pred p (clip K Y) (H U d.val) z) ?_ ?_
  · intro x y h
    exact congrArg (fun v => K * v) (reads_pred p (clip K Y) (H U d.val) x y h)
  exact (recover p Y (H U d.val) K M a.p_nonneg (a.nonneg _) a.p_sum
    (a.norm U htU) hK (a.local_cost U htU)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm)
      (zero_le_one.trans hK.le))).trans hacc)

end UniversalClique.FiniteScore
