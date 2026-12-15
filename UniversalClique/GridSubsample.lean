module

public import UniversalClique.GridVertices

/-!
# Reusing one injection for a second grid

The smaller grid can be chosen after a depth has been fixed. Its
marks may also read the physical identities at any fixed positions
outside the grid, for example the whole previously selected prefix.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset

abbrev Slots (n D : ℕ) := Index n D ⊕ Index n D

variable {n D R : ℕ} {C P W Y : Type}
  (f : Slots n D ↪ Slots 1 R) (c : C → Slots 1 R)
  (m : W × (C → P) → Finset (P × Bool) → Finset (P × Bool) → Y)

def subMarks : Marks n D (W × Assignment 1 R P) Y :=
  fun S T z => sampleMarks m S T ((z.1,fun a => z.2 (c a)),f.trans z.2)

theorem sub_exchangeable [Fintype P] [DecidableEq P] (p : W → ℝ)
    (hc : ∀ a, c a ∉ Set.range f) :
    Exchangeable (uniform 1 R P p) (subMarks f c m) := by
  classical
  intro π τ
  let θ : Equiv.Perm (Slots n D) := Equiv.sumCongr π τ
  let e := Equiv.ofInjective f f.injective
  let ρ := θ.extendDomain e
  let σ : Equiv.Perm (Assignment 1 R P) := Equiv.embeddingCongr ρ.symm (Equiv.refl _)
  refine ⟨Equiv.prodCongr (Equiv.refl _) σ,fun _ => rfl,?_⟩
  rintro S T ⟨w,g⟩
  have he : f.trans (σ g) = θ.toEmbedding.trans (f.trans g) := by
    refine Function.Embedding.ext fun x => congrArg g ?_
    exact θ.extendDomain_apply_image e x
  have hfix : (fun a => σ g (c a)) = fun a => g (c a) := by
    refine funext fun a => congrArg g ?_
    exact θ.extendDomain_apply_not_subtype e (hc a)
  change sampleMarks m S T ((w,fun a => σ g (c a)),f.trans (σ g)) = _
  rw [he,hfix]
  simp only [subMarks,sampleMarks,physical,rename,map_map]
  rfl

end UniversalClique.Grid
