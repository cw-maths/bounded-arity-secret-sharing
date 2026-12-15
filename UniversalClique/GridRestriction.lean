module

public import UniversalClique.GridView
public import UniversalClique.GridChunk

/-!
# Restricting a grid after fixing a prefix of layers

Each restricted mark records all combinations with old supports.
The two permutations of the smaller grid extend to permutations of
the original grid fixing the old supports pointwise.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset

variable {n D R : ℕ} {Ω Y : Type}

def push (f : Index n D ↪ Index 1 R) (S : Support n D) : Support 1 R :=
  S.map (Function.Embedding.prodMap f (Function.Embedding.refl Bool))

abbrev Prefix (R d : ℕ) := {S : Support 1 R // Old d S}

def restrictGrid (m : Marks 1 R Ω Y) (f : Index n D ↪ Index 1 R) (d : ℕ) :
    Marks n D Ω (Prefix R d → Prefix R d → Y) :=
  fun S T z U V => m (push f S ∪ U.val) (push f T ∪ V.val) z

theorem rename_push (f : Index n D ↪ Index 1 R) (π : Equiv.Perm (Index n D))
    (ρ : Equiv.Perm (Index 1 R)) (hr : ∀ x, ρ (f x) = f (π x)) (S : Support n D) :
    rename ρ (push f S) = push f (rename π S) := by
  unfold push rename
  rw [map_map,map_map]
  apply congrArg (fun e : Index n D × Bool ↪ Index 1 R × Bool => S.map e)
  exact Function.Embedding.ext (fun x => Prod.ext (hr x.1) rfl)

theorem rename_prefix (f : Index n D ↪ Index 1 R) (d : ℕ)
    (hf : ∀ x, ¬ Past d (f x)) (ρ : Equiv.Perm (Index 1 R))
    (hr : ∀ x, x ∉ Set.range f → ρ x = x) (U : Prefix R d) :
    rename ρ U.val = U.val := by
  have hf' (x : Index 1 R × Bool) (hx : x ∈ U.val) :
      (Equiv.prodCongr ρ (Equiv.refl Bool)).toEmbedding x = x := by
    refine Prod.ext (hr x.1 ?_) rfl
    rintro ⟨y,hy⟩
    exact hf y (hy.symm ▸ U.property x hx)
  ext x
  rw [rename,mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hf' y hy]
  · exact fun hx => ⟨x,hx,hf' x hx⟩

theorem restrict_exchangeable (p : Ω → ℝ) (m : Marks 1 R Ω Y)
    (f : Index n D ↪ Index 1 R) (d : ℕ) (hf : ∀ x, ¬ Past d (f x))
    (h : Exchangeable p m) : Exchangeable p (restrictGrid m f d) := by
  intro π τ
  obtain ⟨ρ,hr,hs⟩ := extend_perm f π
  obtain ⟨θ,ht,hu⟩ := extend_perm f τ
  obtain ⟨σ,hp,hm⟩ := h ρ θ
  have union (g : Equiv.Perm (Index 1 R)) (A B : Support 1 R) :
      rename g (A ∪ B) = rename g A ∪ rename g B := map_union A B
  refine ⟨σ,hp,?_⟩
  intro S T z
  funext U V
  simp only [restrictGrid, hm, union, rename_push f π ρ hr, rename_push f τ θ ht,
    rename_prefix f d hf ρ hs, rename_prefix f d hf θ hu]

end UniversalClique.Grid
