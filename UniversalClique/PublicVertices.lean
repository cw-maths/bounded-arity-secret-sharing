module

public import UniversalClique.ResampleEdges
public import UniversalClique.RevealMark

/-!
# Conditioning independent vertices on public projections

A public edge model may use the outside data and the projected vertices.
Under this model, disclosing the projected vertices and the public edges
updates each vertex law separately. Replacing the model public law by
the actual public law costs at most the original joint TV error again.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArmRepair

open RelativeEntropy MergeUpper Finset
open scoped Classical

variable {Ω H X : Type} [Fintype Ω] [Fintype H] [Fintype X]

theorem rebase (p : Ω → ℝ) (x : Ω → X) (h : Ω → H) (w : H → ℝ) (k : H → X → ℝ)
    (hk : ∀ t a, 0 ≤ k t a) (hk1 : ∀ t, ∑ a, k t a = 1) :
    err p x h k ≤ 2 * tv (marginal p (fun z => (x z,h z))) (attach w k) := by
  have hm : marginal (attach w k) Prod.snd = w := by
    funext t
    rw [marginal,Fintype.sum_prod_type]
    simp [attach,← mul_sum,hk1]
  have hp : marginal (marginal p (fun z => (x z,h z))) Prod.snd = marginal p h :=
    funext (marginal_comp p (fun z => (x z,h z)) Prod.snd)
  have ht := contract (marginal p (fun z => (x z,h z))) (attach w k) Prod.snd
  rw [hm,hp] at ht
  rw [two_mul]
  refine (triangle _ (attach w k) _).trans (add_le_add le_rfl ?_)
  rw [attach_change _ _ k hk hk1]
  simpa only [tv,abs_sub_comm] using ht

variable {I J V A B : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype A]
  [Fintype J] [DecidableEq J] [Fintype B]
  (w : H → ℝ) (k : H → I → V → ℝ) (g : H → I → V → A)
  (M : H → (I → A) → J → B → ℝ)

def disclosure (a : H × (I → V)) := fun i => g a.1 i (a.2 i)

def publicEdges (a : H × (I → V)) := M a.1 (disclosure g a)

abbrev Public (H I A J B : Type) := H × (I → A) × (J → B)

def publicWeight (t : Public H I A J B) :=
  (w t.1 * ∏ i, marginal (k t.1 i) (g t.1 i) (t.2.1 i)) *
    ∏ j, M t.1 t.2.1 j (t.2.2 j)

def posterior (t : Public H I A J B) (v : I → V) :=
  ∏ i, update (k t.1 i) (g t.1 i) (t.2.1 i) (v i)

omit [Fintype H] [Fintype A] [DecidableEq I] in
theorem posterior_mass (hk : ∀ t i x, 0 ≤ k t i x)
    (t : H) (u : I → A) (v : I → V) :
    (∏ i, marginal (k t i) (g t i) (u i)) *
      (∏ i, update (k t i) (g t i) (u i) (v i)) =
      if disclosure g (t,v) = u then ∏ i, k t i (v i) else 0 := by
  rw [← prod_mul_distrib]
  simp only [update_mass _ _ (hk _ _)]
  split
  · next h =>
      exact prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [Fintype A] in
theorem public_factor (hk : ∀ t i x, 0 ≤ k t i x) :
    marginal (ArmProduct.site (ArmProduct.site w k) (publicEdges g M))
      (fun z => (z.1.2,z.1.1,disclosure g z.1,z.2)) =
    ArmRepair.attach (publicWeight w k g M) (posterior k g) := by
  funext z
  rcases z with ⟨v,t,u,y⟩
  rw [marginal,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold attach publicWeight posterior
  dsimp only
  rw [mul_right_comm _ _ (∏ i, update _ _ _ _),mul_assoc (w t),posterior_mass k g hk]
  by_cases he : disclosure g (t,v) = u <;> simp [ite_and,ArmProduct.site,publicEdges,he]

/-- The first error compares the joint outside and vertex law to
independent vertices given the outside. Each remaining error tests a
public edge given the outside, all vertices and all other public edges. -/
theorem disclose_vertices [DecidableEq B] (p : Ω → ℝ) (h : Ω → H)
    (v : Ω → I → V) (y : Ω → J → B)
    (hp1 : ∑ z, p z = 1) (hw1 : ∑ t, w t = 1)
    (hk : ∀ t i x, 0 ≤ k t i x) (hk1 : ∀ t i, ∑ x, k t i x = 1)
    (hM : ∀ t u j b, 0 ≤ M t u j b) (hM1 : ∀ t u j, ∑ b, M t u j b = 1) :
    err p v (fun z => (h z,disclosure g (h z,v z),y z)) (posterior k g) ≤
      2 * (tv (marginal p (fun z => (h z,v z))) (ArmProduct.site w k) +
        ∑ j, loss p (fun z => (h z,v z)) y (publicEdges g M) j) := by
  have hn (t : Public H I A J B) (r : I → V) : 0 ≤ posterior k g t r :=
    prod_nonneg fun i _ => update_nn _ _ (hk _ i) _ _
  have hs (t : Public H I A J B) : ∑ r, posterior k g t r = 1 := by
    unfold posterior
    rw [← Fintype.prod_sum (κ := fun _ : I => V)
      (fun i => update (k t.1 i) (g t.1 i) (t.2.1 i))]
    simp only [update_sum _ _ (hk1 _ _),prod_const_one]
  have hc := resample_all p (fun z => (h z,v z)) y (ArmProduct.site w k) (publicEdges g M)
    (fun t r => (t.2,t.1,disclosure g t,r)) hp1 (ArmProduct.site_sum hw1 hk1)
    (fun _ _ _ => hM _ _ _ _) (fun _ _ => hM1 _ _ _)
  rw [public_factor w k g M hk] at hc
  exact (rebase p v _ (publicWeight w k g M) _ hn hs).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

end UniversalClique.ArmRepair
