module

public import UniversalClique.NativeDecoderProbesLaw

/-!
# The public marginal across changing split channels

The full reference law changes when the set of real outsiders changes.
For tests which only use the permitted public inputs, we can instead
evaluate on the original setup with all its keys and independent probes.
Only the selected target set determines which message to use.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy FiniteScore FiniteSetup
open scoped Classical

variable {k n d D R t : ℕ} {P E X A : Type}
    (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)

/-- The test can use the message, public value, assignment, real outside
keys and all positive probes. -/
def PublicOn (H : Experiment k t R X P E × X → A) : Prop :=
  ∃ G, H = publicInputs hd f l G

theorem PublicOn.pair {H : Experiment k t R X P E × X → A} {B : Type}
    {K : Experiment k t R X P E × X → B}
    (h : PublicOn hd f l H) (g : PublicOn hd f l K) :
    PublicOn hd f l (fun z => (H z,K z)) := by
  obtain ⟨F,rfl⟩ := h
  obtain ⟨G,rfl⟩ := g
  exact ⟨fun j x w => (F j x w,G j x w),rfl⟩

theorem PublicOn.enlarge {d' D' : ℕ} {hd' : d' ≤ R} {f' : Slots n D' ↪ Slots 1 R}
    {l' : ℕ} {H : Experiment k t R X P E × X → A} (h : PublicOn hd f l H)
    (hs : ∀ j : Selection P E k R, outsiders hd f l j ⊆ outsiders hd' f' l' j) :
    PublicOn hd' f' l' H := by
  obtain ⟨F,rfl⟩ := h
  exact ⟨fun j x w => F j (x.1,x.2.1,fun a => x.2.2 ⟨a.val,hs j a.property⟩) w,rfl⟩

variable [Fintype X] [Fintype P] [Fintype E] (v : FiniteSetup k X)
    (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
    (hf : Placed d f)

private theorem comparison_public (T B : Finset (Fin k)) (F : X × X × (B → X) → ℝ) :
    (∑ a, v.comparison T B a * F a.2) =
      ∑ w, weights v.law w * F (message T w,outside B w) := by
  rw [← marginal_sum (v.comparison T B) Prod.snd F,
    FiniteSetup.comparison,split_second _ (v.original_nn _ _),marginal_sum,
    original,marginal_sum,withBit,← weights_map,marginal_sum]
  rfl

set_option maxHeartbeats 600000 in
theorem channel_public_original (H : Experiment k t R X P E × X → A)
    (h : PublicOn hd f l H) (a : A) :
    marginal ((channel v p t hp hP hk hd f hf l).refLaw v) H a =
      ∑ j : Selection P E k R, (Fintype.card (Selection P E k R) : ℝ)⁻¹ *
        ∑ w, weights v.law w * ∑ g : Probes k t X, probeMass p w.2.1 g *
          (if H (label j (((w.2.1,w.2.2.1),g),message (selected f j) w)) = a
            then (1 : ℝ) else 0) := by
  obtain ⟨G,rfl⟩ := h
  let F := fun (j : Selection P E k R) (w : Inputs hd f l X j) (g : Probes k t X) =>
    if G j w.2 g = a then (1 : ℝ) else 0
  let q := (channel v p t hp hP hk hd f hf l).refLaw v
  have he : marginal q (publicInputs hd f l G) a =
      ∑ y, q y * testOnInputs hd f l F y := by
    simp only [marginal,testOnInputs,F,mul_ite,mul_one,mul_zero]
    rfl
  rw [he,channel_ref_test hd f l v p t hp hP hk hf F]
  refine sum_congr rfl fun j _ => congrArg ((Fintype.card (Selection P E k R) : ℝ)⁻¹ * ·) ?_
  exact comparison_public v (selected f j) (outsiders hd f l j)
    (fun b => ∑ g : Probes k t X, probeMass p b.2.1 g *
      (if G j b g = a then (1 : ℝ) else 0))

/-- Even non-nested outside sets are allowed when the same observation
is public for both choices. -/
theorem channel_public_overlap {d' D' : ℕ} (hd' : d' ≤ R) (f' : Slots n D' ↪ Slots 1 R)
    (hf' : Placed d' f') (l' : ℕ) (hs : ∀ j : Selection P E k R, selected f j = selected f' j)
    (H : Experiment k t R X P E × X → A)
    (h : PublicOn hd f l H) (h' : PublicOn hd' f' l' H) :
    marginal ((channel v p t hp hP hk hd f hf l).refLaw v) H =
      marginal ((channel v p t hp hP hk hd' f' hf' l').refLaw v) H := by
  funext a
  rw [channel_public_original hd f l v p hp hP hk hf H h,
    channel_public_original hd' f' l' v p hp hP hk hf' H h']
  simp only [hs]

end UniversalClique.Native
