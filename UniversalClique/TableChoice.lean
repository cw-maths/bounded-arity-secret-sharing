module

public import UniversalClique.TableTransport

/-!
# A bounded family of movable public panels

A candidate remembers how to fit its observations into a later array.
The size bound accounts for all resources needed to move it, including
the cardinality of the product of its rounding alphabets.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset FiniteScore FiniteSetup Replica RelativeEntropy
open scoped Classical

structure Candidate (r : Reservoir) (m : ℕ) where
  n : ℕ
  d : ℕ
  s : ℕ
  D : ℕ
  l : ℕ
  L : ℕ
  Y : Type
  Z : Type
  [fy : Fintype Y]
  [fz : Fintype Z]
  r₁ : ℝ → Y
  r₂ : ℝ → Z
  a : Fin m ↪ Role n d
  O : Finset (Role n d)
  U : Finset (Fin n)
  e : Layout n d r.R r.P r.E
  b : FiniteScore.Sample n d r.k
  hs : s ≤ r.R
  f : Slots m D ↪ Slots 1 r.R
  hf : Placed s f
  ha : ∀ q : Selection r.P r.E r.k r.R, a.trans (restrictSample e q) = keyTargets q.1 f q.2
  hdj : Disjoint (univ.map a) O
  full : univ.map a ∪ O = FiniteScore.native d U
  hu : 2 ≤ U.card
  hn : n ≤ Fintype.card r.P
  visible : PublicOn hs f l (panel (t := r.t) e b (fun w x =>
    (r.v.mixMark r.p b U r₁ w x,r.v.mixMark r.p b U r₂ w x)) O L)

attribute [instance] Candidate.fy Candidate.fz

namespace Candidate

variable {r : Reservoir} {m c : ℕ} (A : Candidate r m)
    (test : PhysicalTests r.k r.X) (hc : c ≤ r.t)

def size := A.n + A.d * A.n + A.O.card + A.L + Fintype.card (A.Y × A.Z)

def view : Disclosure r m where
  d := A.s
  D := A.D
  hd := A.hs
  f := A.f
  hf := A.hf
  l := A.l
  H := Replica.Display (Fin r.k) (Option A.Y × Option A.Z) (r.t+1)
  h := panel A.e A.b (fun w x =>
    (r.v.mixMark r.p A.b A.U A.r₁ w x,r.v.mixMark r.p A.b A.U A.r₂ w x)) A.O A.L
  visible := A.visible

def probes : r.Draw → PublicBits m c := Native.publicBits A.f (selectDecoder A.f test) (Fin.castLE hc)

def score (y : PublicBits m c) := energy A.view.law (atom (A.probes test hc) y) A.view.h

theorem bounds (y : PublicBits m c) : 0 ≤ A.score test hc y ∧ A.score test hc y ≤ 1 :=
  atom_energy_bounds _ _ _ y A.view.nn A.view.norm

theorem initial (r : Reservoir) (hm : 2 ≤ m) (hR : m ≤ r.R) :
    ∃ A : Candidate r m, A.size ≤ m+1 := by
  have hp := r.hP
  have hk := r.hk
  obtain ⟨U,a,O,hU,hO,hdj,hfull⟩ := allocate_split_roles m m m 0 le_rfl le_rfl
  obtain ⟨f,hf⟩ := placement (n := m) (d := 0) (D := 0) (R := r.R) (by simpa)
  have hn : m ≤ Fintype.card r.P := by omega
  let σ : Fin 0 × Fin m ↪ r.E := ⟨fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩
  obtain ⟨e,_,he⟩ := ordered_outside_layout (k := r.k) (Nat.zero_le r.R) f hf
    (Nat.zero_le 0) a O U (by omega) hdj hfull hn σ
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Role m 0) ≤ Fintype.card (Fin r.k) by
      simp only [Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega)
  refine ⟨⟨m,0,0,0,0,0,Unit,Unit,fun _ => (),fun _ => (),
    a,O,U,e,b,Nat.zero_le _,f,hf,fun q => (he q).1,hdj,hfull,by omega,hn,
    panel_public _ _ _ _ _ _ _ _ (fun q => (he q).2.2.1)⟩,?_⟩
  simp [size,hO]

/-- Keep an independently prescribed rounding in the same alphabet. -/
theorem encode {N M J : ℕ} (ha : A.size ≤ N) (hj : N * (M+1) ≤ J)
    (extra : ℝ → Fin (M+1)) :
    ∃ (ρ : ℝ → Fin (J+1)) (π₁ : Fin (J+1) → A.Y) (π₂ : Fin (J+1) → A.Z)
      (π₃ : Fin (J+1) → Fin (M+1)),
      π₁ ∘ ρ = A.r₁ ∧ π₂ ∘ ρ = A.r₂ ∧ π₃ ∘ ρ = extra := by
  unfold size at ha
  have hp : Fintype.card (A.Y × A.Z) ≤ N := by omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((A.Y × A.Z) × Fin (M+1)) ≤ Fintype.card (Fin (J+1)) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ hp).trans (hj.trans J.le_succ))
  let h := Function.extend g id (fun _ => ((A.r₁ 0,A.r₂ 0),extra 0))
  have hh (x) : h (g x) = x := g.injective.extend_apply _ _ x
  refine ⟨fun w => g ((A.r₁ w,A.r₂ w),extra w),fun i => (h i).1.1,
    fun i => (h i).1.2,fun i => (h i).2,?_,?_,?_⟩ <;>
    funext w <;> simp only [Function.comp_apply,hh]

end Candidate

end UniversalClique.Native.Table
