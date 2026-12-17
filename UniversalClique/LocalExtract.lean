module

public import UniversalClique.LocalRows
public import UniversalClique.RepairSingleton

/-!
# From the two repair comparisons to a normalized public table
-/

@[expose] public section
noncomputable section

namespace UniversalClique.LocalDraw

open Finset hiding attach
open ArrayModel Selective RelativeEntropy FiniteScore ArmRepair MergeUpper
open scoped Classical

variable {k m : ℕ} {V A L X H Y W D F Ω J U : Type} [Fintype Y] [Fintype X] [Fintype H]
    [Fintype V] [Fintype A] [Fintype L] [Fintype W] [Fintype D] [Fintype F] [Fintype Ω]
    [Fintype J] [Fintype U] (a : OutsideChannel k m U J Ω) (v : FiniteSetup k U)
    (d : W → LocalDraw m V A L X H Y) (b : W → Kernels m V A L)
    (o : Ω → D × F) (g : F → Outcome m V A L × W)
    (K : F → D → Answers m Y → ℝ) (hK : ∀ h x, Law (K h x))
    (z : Ω → Outcome m V A L) (p : Ω → W) (R : Ω → Answers m Y → ℝ)

include hK in
theorem extracts {C δ ε η α β : ℝ} (hm : 2 ≤ m) (ha : v.Accurate δ) (hw : v.setup.Within C)
    (w : F → ℝ) (h : tv (push (retain K) (marginal (a.refLaw v) o))
      (attach w (publicCoarse d ∘ g)) ≤ α)
    (hg : ∀ x, g (o x).2 = (z x,p x))
    (hR : ∀ x, K (o x).2 (o x).1 = R x)
    (hb : err (a.refLaw v) z p (fun t => (b t).law) ≤ β)
    (ht : 2*α + β ≤ η/4)
    (hp : ∀ s, marginal (a.law v s) p = marginal (a.refLaw v) p)
    (hi : ∀ i, marginal (attach (a.law v false) R) (jointView z p i) =
      marginal (attach (a.law v true) R) (jointView z p i))
    (he : ∀ s, (∑ x, a.law v s x * ∑ u, R x u *
      (if u.1 = fun _ => s then 0 else 1)) ≤ ε/8) :
    v.Extracts m ε η := by
  let r := marginal (a.refLaw v) p
  obtain ⟨hr,hq⟩ := a.laws v hm ha hw
  have hr' : Law r := ⟨marginal_nonneg hr.nn _,(total _ _).trans hr.norm⟩
  have hR' (x) : Law (R x) := hR x ▸ hK (o x).2 (o x).1
  have eq : release d o g K = send d z p R := by
    funext x
    simp only [release,send,hg,hR]
  refine PublicNormalize.extracts (a.post _ (release_law d o g K hK)) v hm ha hw
    (fun t => (d t).model (b t)) (fun t => (d t).decoder) r hr' ?_ ?_ ?_ ?_ ?_
  · intro t
    rw [OutsideChannel.post_ref,eq]
    exact send_sum d z p R _ hR' t
  · intro s t
    rw [OutsideChannel.post_law,eq,send_sum d z p R _ hR',hp]
  · intro t
    simp only [OutsideChannel.post_law,eq]
    exact send_private d z p R _ hi t _
  · intro s
    simp only [OutsideChannel.post_law,eq]
    exact (send_error d z p R _ hm (hq s).nn hR' s).trans (he s)
  · refine (channel_distance d o g K hK a v b r w h ?_).trans ht
    simp only [hg]
    exact hb

end UniversalClique.LocalDraw
