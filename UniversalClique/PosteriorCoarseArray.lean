module

public import UniversalClique.PosteriorCoarseLift
public import UniversalClique.NativeArray

/-!
# Native arrays after adjoining the public decoder probes

The native model may be obtained on a marginal, as in the split channel.
The bound below retains the original public values, their joint law with
the probes, and the same no-signalling kernels. The posterior discrepancy
uses only the native vertices and edges, before choosing those kernels.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open RelativeEntropy ArmRepair ArrayModel FiniteScore
open scoped Classical

theorem Models.with_probes {Ω W H V F A L B G : Type}
    [Fintype Ω] [Fintype W] [Fintype H] [Fintype V] [Fintype F]
    [Fintype A] [Fintype L] [Fintype B] [Fintype G] {n : ℕ}
    {p : Ω → ℝ} {w : Ω → W} {h : W → H} {v : W → Fin n → V}
    {g : V → F} {y : W → Pair n → Mark A L} {pub : A → B}
    {dummy : A} {δ : ℝ} (hm : Models (marginal p w) h v g y pub dummy δ)
    (hp : ∀ z, 0 ≤ p z) (u : Ω → G) :
    let c := announced h v g y pub
    ∃ k : Announced n H F B → Kernels n V A L, (∀ t, (k t).dummy = dummy) ∧
      err p (fun z => (k (c (w z))).draw (v (w z)) (y (w z)))
        (fun z => (u z,c (w z))) (fun t => (k t.2).law) ≤
          posteriorGap p u (fun z => (v (w z),y (w z))) (c ∘ w) + δ := by
  intro c
  obtain ⟨k,hd,hk⟩ := hm
  let x := fun a => (k (c a)).draw (v a) (y a)
  let b := fun t => (k t).law
  have he : err p (x ∘ w) (c ∘ w) b ≤ δ := by
    have heq {Y : Type} (f : W → Y) :
        marginal (marginal p w) f = marginal p (f ∘ w) :=
      funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) p w f)
    change err (marginal p w) x c b ≤ δ at hk
    rw [err,heq,heq] at hk
    exact hk
  refine ⟨k,hd,(posterior_lift p u (x ∘ w) (c ∘ w) b hp).trans
    (add_le_add (posterior_forget _ _ _ _ _ ?_) he)⟩
  intro a a' ha
  obtain ⟨⟨hv,hy⟩,hc⟩ := Prod.mk.inj ha |>.imp_left Prod.mk.inj
  simp only [Function.comp_apply] at hc
  simp only [Function.comp_apply,x,hv,hy,hc]

end UniversalClique.Native
