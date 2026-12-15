module

public import UniversalClique.ArrayRepair
public import UniversalClique.PublicVertices

/-!
# Joint approximation by exact arrays at every public value

All prediction errors are computed before conditioning, so a rare public
value does not inflate the bound. The corrected reference keeps the
actual public distribution and uses exact no-signalling kernels.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open ArrayModel RelativeEntropy MergeUpper Finset
open scoped Classical

variable {m : ℕ} {Ω W V A L : Type} [Fintype Ω] [Fintype W] [Fintype V] [Fintype A] [Fintype L]

theorem mixture_law (r : W → ℝ) (b : W → Kernels m V A L) :
    marginal (ArmProduct.site (ArmRepair.attach r (fun t => (b t).vertices))
      (fun z => (b z.2).edges z.1)) (fun z => ((b z.1.2).draw z.1.1 z.2,z.1.2)) =
      ArmRepair.attach r (fun t => (b t).law) := by
  funext z
  rcases z with ⟨x,t⟩
  rw [marginal,Fintype.sum_prod_type,Fintype.sum_prod_type,ArmRepair.attach,
    Kernels.law,marginal,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single t]
  · simp [ArmProduct.site,ArmRepair.attach,mul_ite,mul_assoc]
  · intro u _ hut
    simp [hut]
  simp

variable (p : Ω → ℝ) (h : Ω → W) (v : Ω → Fin m → V) (y : Ω → Pair m → Mark A L)
  (w : W → Fin m → V → ℝ) (a : W → Fin m → Fin m → V → A → ℝ)
  (k : W → Pair m → V → V → Mark A L → ℝ)

/-- Retain all vertices, public data and all other edges. Only the
upper triangle needs the two extra arm predictions. -/
def charge (i : Pair m) : ℝ :=
  let u := fun z => (v z,h z)
  let e := loss p u y (fun b j => k b.2 j (b.1 j.1) (b.1 j.2)) i
  if i.1 < i.2 then
    3 * e + err p (fun z => (y z i).1) (rest u y i)
      (fun t => a t.1.2 i.1 i.2 (t.1.1 i.1)) +
      err p (fun z => (y z i).2.1) (rest u y i)
        (fun t => a t.1.2 i.2 i.1 (t.1.1 i.2))
  else e

theorem repair_array (dummy : A) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hw : ∀ t i u, 0 ≤ w t i u) (hw1 : ∀ t i, ∑ u, w t i u = 1)
    (ha : ∀ t i j u x, 0 ≤ a t i j u x) (ha1 : ∀ t i j u, ∑ x, a t i j u x = 1)
    (hk : ∀ t i u r x, 0 ≤ k t i u r x) (hk1 : ∀ t i u r, ∑ x, k t i u r x = 1) :
    ∃ b : W → Kernels m V A L, (∀ t, (b t).dummy = dummy) ∧
      (∀ t, (b t).w = w t) ∧ (∀ t, (b t).p = a t) ∧
      (∀ t i u r, marginal ((b t).e i u r) (fun x => x.2.2) =
        marginal (k t i u r) (fun x => x.2.2)) ∧
      err p (fun z => (b (h z)).draw (v z) (y z)) h (fun t => (b t).law) ≤
        err p v h (fun t u => ∏ i, w t i (u i)) + ∑ i, charge p h v y a k i := by
  choose b hd hb hw' hl he ht using fun t =>
    repair_kernels (w t) (a t) (k t) dummy (hw t) (hw1 t) (ha t) (ha1 t) (hk t) (hk1 t)
  refine ⟨b,hd,hb,hw',hl,?_⟩
  let u := fun z => (v z,h z)
  have hn : ∑ z, ArmRepair.attach (marginal p h) (fun t => (b t).vertices) z = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [ArmRepair.attach,← mul_sum,Kernels.vertices_sum,mul_one,total,hp1]
  have hh := resample_all p u y (ArmRepair.attach (marginal p h) (fun t => (b t).vertices))
    (fun z => (b z.2).edges z.1) (fun z r => ((b z.2).draw z.1 r,z.2))
    hp1 hn (fun _ _ _ => (b _).e_nn _ _ _ _) (fun _ _ => (b _).e_sum _ _ _)
  rw [mixture_law] at hh
  refine hh.trans (add_le_add ?_ (sum_le_sum fun i _ => ?_))
  · have hv (t : W) : (b t).vertices = fun r => ∏ i, w t i (r i) := by
      funext r
      rw [Kernels.vertices,hb]
    simp only [err,u,hv,le_refl]
  by_cases hi : i.1 < i.2
  · have H := repaired_error p (fun z => y z i) (rest u y i)
      (fun t => k t.1.2 i (t.1.1 i.1) (t.1.1 i.2))
      (fun t => (b t.1.2).e i (t.1.1 i.1) (t.1.1 i.2))
      (fun t => a t.1.2 i.1 i.2 (t.1.1 i.1)) (fun t => a t.1.2 i.2 i.1 (t.1.1 i.2)) hp
      (fun t => ht _ i hi _ _)
    simpa only [charge,loss,Kernels.edges,u,ite_eq_left hi] using H
  simp only [charge,loss,Kernels.edges,u,ite_eq_right hi,he _ i hi,le_refl]

end UniversalClique.ArmRepair
