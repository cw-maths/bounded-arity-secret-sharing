module

public import UniversalClique.GridRecords
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Encoding a row record independently of the reservoir size

At depth d only the live endpoint and the first d layers are in use.
Reindex those supports by a grid with d layers. The resulting alphabet
depends only on the mark alphabet and the chosen depth.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open Finset FiniteScore
open scoped Classical

abbrev Record (Y : Type) (d : ℕ) := Support 1 d → Support 1 d → Option Y

/-- Build the two function spaces one at a time so downstream proofs
can use the instance with Lean's default synthesis limits. -/
instance recordFintype (Y : Type) [Fintype Y] (d : ℕ) : Fintype (Record Y d) := by
  let _ : Fintype (Support 1 d → Option Y) := inferInstance
  unfold Record
  infer_instance

variable {R d : ℕ} {Ω Y : Type}

def liftIndex (hd : d ≤ R) : Index 1 d ↪ Index 1 R where
  toFun x := (x.1.map (Fin.castLE hd),x.2)
  inj' := by
    rintro ⟨_|k,i⟩ ⟨_|l,j⟩ h <;> simp_all

private theorem prefix_onto (hd : d ≤ R) (S : Support 1 R) (h : FullPrefix d S) :
    ∃ U : Support 1 d, push (liftIndex hd) U = S := by
  let f := Function.Embedding.prodMap (liftIndex hd) (Function.Embedding.refl Bool)
  refine ⟨univ.filter (fun x => f x ∈ S),?_⟩
  ext x
  rw [push,mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_filter.mp hy).2
  intro hx
  have he : ∃ y, f y = x := by
    rcases h x hx with ⟨r,hr,hrd⟩|hl
    · refine ⟨((some ⟨r.val,hrd⟩,x.1.2),x.2),Prod.ext (Prod.ext ?_ rfl) rfl⟩
      exact hr.symm
    · exact ⟨(live d 0,x.2),Prod.ext hl.symm rfl⟩
  obtain ⟨y,hy⟩ := he
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy.symm ▸ hx⟩,hy⟩

variable (m : Marks 1 R Ω Y) (d : ℕ)

def encode (z : Ω) : Record Y d := fun S T =>
  if hd : d ≤ R then rowPrefix m d z (push (liftIndex hd) S) (push (liftIndex hd) T)
  else none

theorem encode_reads : Reads (rowPrefix m d) (encode m d) := by
  intro x y h
  funext S T
  simp only [encode,h]

theorem read_encode (hd : d ≤ R) : Reads (encode m d) (rowPrefix m d) := by
  intro x y h
  funext S T
  by_cases hs : FullPrefix d S ∧ Old d T
  · obtain ⟨U,hu⟩ := prefix_onto hd S hs.1
    obtain ⟨V,hv⟩ := prefix_onto hd T (fun t ht => Or.inl (hs.2 t ht))
    simpa only [encode,dite_eq_left hd,hu,hv] using congrFun (congrFun h U) V
  simp only [rowPrefix,ite_eq_right hs]

end UniversalClique.Grid
