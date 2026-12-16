module

public import UniversalClique.TableReplace
public import UniversalClique.TableDrift

/-!
# Local functions of array records for both prediction stages

The readouts are total. Each pair takes the supplied histories of just
its endpoints, with no restriction to the support of either law.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore
open scoped Classical

theorem factor_readout {Ω H Y : Type} [Inhabited Y] {h : Ω → H} {y : Ω → Y}
    (hr : Reads h y) : ∃ g : H → Y, ∀ z, g (h z) = y z := by
  refine ⟨fun b => if e : ∃ z, h z = b then y e.choose else default,?_⟩
  intro z
  have he : ∃ w, h w = h z := ⟨z,rfl⟩
  simp only [dite_eq_left he]
  exact hr _ _ he.choose_spec

namespace Candidate

variable {m D s c d N : ℕ} {r : Reservoir} {B Y : Type} [Fintype B] [Fintype Y] [Inhabited Y] (A : Candidate r m)
    (test : PhysicalTests r.k r.X) (hs : s ≤ r.R) (f : Slots m D ↪ Slots 1 r.R)
    (l : ℕ) (ι : B ↪ r.E) (hu : N+1 ≤ r.t) (ρ : ℝ → Y)
    (hd : d ≤ r.t)

abbrev Panel := Replica.Display (Fin r.k) (TargetBits.Mark (Fin m) (Option A.Y)) (r.t+1)

def replace (e : Layout A.n A.d r.R r.P r.E) (hc : A.L ≤ c) :=
  replacement (t := r.t) f A.a e A.b test (r.v.mixMark r.p A.b A.U A.r₁) hc

local notation "V" => MultiMark B (N+1) Y
local notation "M" => multiMarks ι hu r.v r.p ρ r.P
local notation "ann" => multiAnnouncement (P := r.P) ι hu r.v r.p ρ hs f l
local notation "W" => Announcement m D s V × PublicBits m d
local notation "Rec" => ArrayModel.Site m (Vertex s V) (Arm V)
local notation "Hist" => Site (Fin m) c

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 380000 in
theorem implement (ht : SymmetricTests test) (hf : Placed s f)
    (hA : A.size ≤ c) (hcd : c ≤ d) (hdN : d ≤ N) (hNs : N+1 ≤ s)
    (hb : N+1 ≤ Fintype.card B) (π : Y → A.Y) (hπ : π ∘ ρ = A.r₁) :
    ∃ (e : Layout A.n A.d r.R r.P r.E) (σ : Fin A.d × Fin A.n ↪ B)
      (hc : A.L ≤ c),
      A.Fits f e ∧
      (∀ (q : Selection r.P r.E r.k r.R) z,
        restrictSample e q (.inr z) = q.1 (.inr (ι (σ z)))) ∧
      (∀ x ∈ A.U, ∃ i, At r.k e x i ∧ Available f s i (active A.O x)) ∧
      ∀ model : Announcement m D s V → ArrayModel.Kernels m (Vertex s V) (Arm V) (Cell V),
      let pub := fun w => (ann w,Native.publicBits f (selectDecoder f test) (Fin.castLE hd) w)
      let out := fun w => (model (ann w)).draw (vertices M hs f w.1) (edges M f w.1)
      (∀ i : Fin m, ∃ g : W × Rec → A.Panel, ∀ w : r.Draw,
        g (pub w,(out w).1 i) = A.observe test f e {i} (targetData f w)) ∧
      ∀ j : Pairs m, ∃ g : W × Rec × Rec × Cell V × Hist × Hist → A.Panel,
        ∀ (w : r.Draw) (x : Fin m → Hist),
          g (pub w,(out w).1 j.val.1,(out w).1 j.val.2,(out w).2 j.val,x j.val.1,x j.val.2) =
            A.replace test f e hc x j (targetData f w) := by
  unfold size at hA
  have hc : A.L ≤ c := by omega
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin A.d × Fin A.n) ≤ Fintype.card B by
      simp only [Fintype.card_prod,Fintype.card_fin]
      omega)
  obtain ⟨e,he,hz,_,h,H⟩ := short_private (k := r.k) f A.a hs hf A.O A.U A.hdj
    A.full (by omega) A.hn A.hu σ ι
  refine ⟨e,σ,hc,he,hz,h,?_⟩
  intro model pub out
  constructor
  · intro i
    unfold observe
    rw [← hπ]
    exact factor_readout ((H l hu hd (hc.trans hcd) (by omega) A.b r.v r.p ρ π test ht model).1 i)
  intro j
  let arg := fun z : r.Draw × (Fin m → Hist) =>
    (pub z.1,(out z.1).1 j.val.1,(out z.1).1 j.val.2,(out z.1).2 j.val,
      z.2 j.val.1,z.2 j.val.2)
  let value := fun z : r.Draw × (Fin m → Hist) => A.replace test f e hc z.2 j (targetData f z.1)
  suffices Reads arg value by
    obtain ⟨g,hg⟩ := factor_readout this
    exact ⟨g,fun w x => hg (w,x)⟩
  rintro ⟨w,x⟩ ⟨w',x'⟩ harg
  obtain ⟨hp,harg⟩ := Prod.mk.inj harg
  obtain ⟨hann,hpub⟩ := Prod.mk.inj hp
  obtain ⟨hi,harg⟩ := Prod.mk.inj harg
  obtain ⟨hj,harg⟩ := Prod.mk.inj harg
  obtain ⟨hij,harg⟩ := Prod.mk.inj harg
  obtain ⟨hxi,hxj⟩ := Prod.mk.inj harg
  refine replacement_eq f A.a e A.b test (r.v.mixMark r.p A.b A.U A.r₁) hc he ht (hc.trans hcd) hd j hpub ?_ ?_
  · rw [← hπ]
    refine private_panel hs f (endpoints j) l σ ι hu r.v r.p ρ π e A.b A.U A.a A.O
      A.hu (by omega) A.full he hz h model hann ?_ ?_
    · intro i hmem
      simp only [endpoints,mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl
      · exact hi
      exact hj
    intro a ha b hb hab
    simp only [endpoints,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (lt_irrefl _ hab).elim
    · exact hij
    · exact (j.property.not_gt hab).elim
    exact (lt_irrefl _ hab).elim
  intro i hmem
  simp only [endpoints,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl
  · exact hxi
  exact hxj

end Candidate
end UniversalClique.Native.Table
