module

public import UniversalClique.GridApproximation
public import UniversalClique.GridRestriction

/-!
# A fresh block after an arbitrary initial segment

Choose a block size for a prescribed endpoint alphabet. Restriction
to the fresh block preserves the distinguished edge and all the
observations in the initial segment.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore RelativeEntropy Finset
open scoped Classical

variable {n D R : ℕ} {Ω Y A : Type}

def noOld (R d : ℕ) : Prefix R d := ⟨∅,fun x hx => (notMem_empty x hx).elim⟩

theorem edge_restrict (m : Marks 1 R Ω Y) (f : Index n D ↪ Index 1 R)
    (i : Fin n) (hi : f (live D i) = live R 0) (d : ℕ) (φ : Y → A) :
    (fun w => φ (w (noOld R d) (noOld R d))) ∘ edge (restrictGrid m f d) i i =
      φ ∘ edge m 0 0 := by
  have he : push f (point D i) = point R 0 := by
    rw [point,push,map_singleton]
    change ({(f (live D i),false)} : Support 1 R) = _
    rw [hi,point]
  funext z
  simp only [Function.comp_apply,edge,restrictGrid,noOld,he,union_empty]

theorem fresh_grid (A B : Type) [Fintype A] [Fintype B] (ε : ℝ) (hε : 0 < ε) :
    ∃ n D : ℕ, 0 < n ∧ 0 < D ∧ ∀ (R d : ℕ), d + (D+1)*n ≤ R →
      ∀ (Ω Y : Type) [Fintype Ω] (p : Ω → ℝ) (m : Marks 1 R Ω Y) (φ : Y → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z = 1) → Grid.Exchangeable p m →
      ∃ (i : Fin n) (f : Index n D ↪ Index 1 R) (l : ℕ), f (live D i) = live R 0 ∧
        (∀ x, x ≠ live D i → Past (d + (D+1)*n) (f x)) ∧
        ∀ (C : Type) [Fintype C] (u : Ω → B) (v : Ω → C),
          Reads (row (restrictGrid m f d) i i) u → Reads (col (restrictGrid m f d) i i) v →
          MergeUpper.tv (marginal p (fun z => (φ (edge m 0 0 z),u z,v z)))
            (fun w => marginal (fun z => p z *
              kernel p (φ ∘ edge m 0 0) (view (restrictGrid m f d) i i l) z w.1)
                (fun z => (u z,v z)) w.2) ≤ ε := by
  obtain ⟨n,D,hn,hD,H⟩ := projected_tv A B 0 ε hε
  refine ⟨n,D,hn,hD,?_⟩
  intro R d hR Ω Y _ p m φ hp hp1 h
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨f,hi,hf⟩ := chunk i hR
  have hfix (x) : ¬ Past d (f x) := by
    by_cases hx : x = live D i
    · rw [hx,hi]
      simp [Past,live]
    exact (hf x hx).1
  let ψ := fun w : Prefix R d → Prefix R d → Y => φ (w (noOld R d) (noOld R d))
  obtain ⟨l,_,_,ht⟩ := H D le_rfl Ω _ p (restrictGrid m f d) ψ hp hp1
    (restrict_exchangeable p m f d hfix h)
  refine ⟨i,f,l,hi,fun x hx => (hf x hx).2,?_⟩
  intro C _ u v hu hv
  have htv := ht i i C u v hu hv
  have he : ψ ∘ edge (restrictGrid m f d) i i = φ ∘ edge m 0 0 :=
    edge_restrict m f i hi d φ
  rw [he] at htv
  refine le_trans (le_of_eq ?_) htv
  apply congrArg₂ MergeUpper.tv
  · exact congrArg (marginal p) (funext fun z => congrArg (fun w => (w,u z,v z))
      (congrFun he z).symm)
  funext w
  refine sum_congr rfl fun z _ => ?_
  by_cases ha : (u z,v z) = w.2 <;> simp [ha]

end UniversalClique.Grid
