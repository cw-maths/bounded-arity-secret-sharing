module

public import UniversalClique.GridCut
public import UniversalClique.RectangleTV

/-!
# A finite projected-edge estimate for (11)

Choose the size of the live grid and a bound on the number of reservoir
layers before seeing the law. One depth works for all endpoint tests.
The last theorem controls joint total variation for one finite record
alphabet chosen in advance. The other record may be arbitrarily large.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore RelativeEntropy
open scoped Classical

theorem projected_edge (A : Type) [Fintype A] (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n N : ℕ, 0 < n ∧ e < N ∧ ∀ D ≥ N, ∀ (Ω Y : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : Marks n D Ω Y) (φ : Y → A), (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      Grid.Exchangeable p m → ∃ d : ℕ, e ≤ d ∧ d < N ∧ ∀ i j a (f g : Ω → ℝ),
        Reads (row m i i) f → Reads (col m j j) g → (∀ z, |f z| ≤ 1) → (∀ z, |g z| ≤ 1) →
        |∑ z, p z * (centered p m φ d a i j z * f z * g z)| ≤ ε := by
  obtain ⟨n,δ,hn,hδ,hacc⟩ := box_accuracy ε hε
  obtain ⟨N,hN,H⟩ := atom_depth (Fin n × Fin n) A e δ hδ
  refine ⟨n,N,hn,hN,?_⟩
  intro D hD Ω Y _ p m φ hp hp1 h
  obtain ⟨d,hd,hen⟩ := H Ω _ p (fun ij => φ ∘ edge m ij.1 ij.2)
    (fun ij => view m ij.1 ij.2) hp hp1 (fun _ _ => view_mono m _ _ (Nat.le_succ _))
  refine ⟨d.val,hd,d.isLt,?_⟩
  intro i j a f g hf hg hfb hgb
  have hc := cut_bound p m φ hn hp hp1 h ⟨d.val,d.isLt.trans_le hD⟩ a δ hδ.le
    (fun k l => hen (k,l) a) i j f g hf hg hfb hgb
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hc.trans hacc) hε.le

theorem projected_tv (A B : Type) [Fintype A] [Fintype B] (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n N : ℕ, 0 < n ∧ e < N ∧ ∀ D ≥ N, ∀ (Ω Y : Type) [Fintype Ω] (p : Ω → ℝ)
      (m : Marks n D Ω Y) (φ : Y → A), (∀ z, 0 ≤ p z) → (∑ z, p z = 1) →
      Grid.Exchangeable p m → ∃ d : ℕ, e ≤ d ∧ d < N ∧ ∀ i j (C : Type) [Fintype C]
        (u : Ω → B) (v : Ω → C), Reads (row m i i) u → Reads (col m j j) v →
        MergeUpper.tv (marginal p (fun z => (φ (edge m i j z),u z,v z)))
          (fun w => ∑ z, if (u z,v z) = w.2 then
            p z * kernel p (φ ∘ edge m i j) (view m i j d) z w.1 else 0) ≤ ε := by
  let c := (Fintype.card A : ℝ) * Fintype.card B
  let δ := ε / (c+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : (Fintype.card A : ℝ) * (Fintype.card B * δ) / 2 ≤ ε := by
    rw [← mul_assoc]
    have he : (c+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    change c * δ / 2 ≤ ε
    linarith only [he,hδ,hε]
  obtain ⟨n,N,hn,hN,H⟩ := projected_edge A e δ hδ
  refine ⟨n,N,hn,hN,?_⟩
  intro D hD Ω Y _ p m φ hp hp1 h
  obtain ⟨d,hd,hdN,hcut⟩ := H D hD Ω Y p m φ hp hp1 h
  refine ⟨d,hd,hdN,?_⟩
  intro i j C _ u v hu hv
  refine (rectangle_tv p (φ ∘ edge m i j) (view m i j d) u v δ ?_).trans ht
  intro a f g hf hg
  exact hcut i j a f g (fun x y hxy => hf x y (hu x y hxy))
    (fun x y hxy => hg x y (hv x y hxy))

end UniversalClique.Grid
