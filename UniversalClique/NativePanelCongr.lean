module

public import UniversalClique.NativePanel

/-!
# Transporting native marks along two role assignments

Equality of the available blocks suffices for equality of the panel.
The physical role names themselves need not be retained.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset
open scoped Classical

variable {W P S : Type} {R : ℕ} (m : Data W P S)

private theorem side_physical (σ : Bool) (w w' : W) (f g : Index 1 R ↪ P) (A : Support 1 R)
    (h : ∀ x ∈ A, ∀ y ∈ A, block m w (f x.1) (f y.1) (x.2 || σ) (y.2 || σ) =
      block m w' (g x.1) (g y.1) (x.2 || σ) (y.2 || σ)) :
    side m σ w (physical f A) = side m σ w' (physical g A) := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have he : (physical f A).map (π.toEmbedding.prodMap (.refl Bool)) = physical g A := by
    rw [physical,physical,map_map]
    refine congrArg (fun e => A.map e) (Function.Embedding.ext fun x => ?_)
    exact Prod.ext (hπ x.1) rfl
  rw [← he]
  apply side_congr
  intro u a hu v b hv
  obtain ⟨⟨x,c⟩,hx,hx'⟩ := mem_map.mp hu
  obtain ⟨⟨y,d⟩,hy,hy'⟩ := mem_map.mp hv
  change (f x,c) = (u,a) at hx'
  change (f y,d) = (v,b) at hy'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy'
  change _ = block m w' (π (f x)) (π (f y)) _ _
  rw [hπ,hπ]
  exact h _ hx _ hy

theorem panel_congr (s : Mode) (z z' : Sample W P R) (A B : Support 1 R)
    (hl : ∀ x ∈ A, ∀ y ∈ A, Agree m z z' (.inl x.1) (.inl y.1) (x.2 || s.1) (y.2 || s.1))
    (hr : ∀ x ∈ B, ∀ y ∈ B, Agree m z z' (.inr x.1) (.inr y.1) (x.2 || s.2) (y.2 || s.2))
    (hc : ∀ x ∈ A, ∀ y ∈ B, Agree m z z' (.inl x.1) (.inr y.1) (x.2 || s.1) (y.2 || s.2)) :
    sampleMarks (panel m s) A B z = sampleMarks (panel m s) A B z' := by
  refine Prod.ext (side_physical m s.1 z.1 z'.1 (rowEmbedding z.2) (rowEmbedding z'.2) A hl)
    (Prod.ext (side_physical m s.2 z.1 z'.1 (colEmbedding z.2) (colEmbedding z'.2) B hr) ?_)
  simp only [sampleMarks,panel,cross,physical,← prodMap_map_product]
  simp only [map_eq_image,image_image]
  apply image_congr
  intro t ht
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  exact hc _ hx _ hy

end UniversalClique.Native
