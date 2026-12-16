module

public import UniversalClique.SelectiveDecoder
public import UniversalClique.DecoderVersions

/-!
# Integrating decoder repair over the observed base

The channel leaves the base observation intact. Its error is charged
once per layer, independently of how many base values or discarded
histories are possible. A change of base marginal is charged separately.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Selective

open Finset hiding attach
open RelativeEntropy FiniteScore MergeUpper ArmRepair
open scoped Classical

variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]

def retain (K : H → X → Y → ℝ) (z : X × H) (w : Y × H) :=
  if z.2 = w.2 then K z.2 z.1 w.1 else 0

omit [Fintype X] in
theorem retain_law (K : H → X → Y → ℝ) (hK : ∀ h x, Law (K h x)) (z : X × H) :
    Law (retain K z) := by
  constructor
  · intro w
    unfold retain
    split
    · exact (hK _ _).nn _
    exact le_rfl
  simp [retain,Fintype.sum_prod_type,(hK _ _).norm]

omit [Fintype Y] in
private theorem retain_attach (K : H → X → Y → ℝ) (w : H → ℝ) (P : H → X → ℝ) :
    push (retain K) (attach w P) = attach w (fun h => push (K h) (P h)) := by
  funext z
  rcases z with ⟨y,h⟩
  simp [push,attach,retain,Fintype.sum_prod_type,mul_ite,mul_assoc,mul_sum]

theorem retain_tv (K : H → X → Y → ℝ) (μ : X × H → ℝ) (w r : H → ℝ)
    (P : H → X → ℝ) (Q : H → Y → ℝ)
    (hw : Law w) (hK : ∀ h x, Law (K h x)) (hQ : ∀ h, Law (Q h))
    {δ : ℝ} (hδ : ∀ h, tv (push (K h) (P h)) (Q h) ≤ δ) :
    tv (push (retain K) μ) (attach r Q) ≤ tv μ (attach w P) + δ + tv w r := by
  refine (triangle _ (attach w Q) _).trans (add_le_add ?_ ?_)
  · refine (triangle _ (push (retain K) (attach w P)) _).trans (add_le_add ?_ ?_)
    · have he (v : X × H → ℝ) : push (retain K) v = marginal (attach v (retain K)) Prod.fst := by
        funext z
        simp [push,marginal,attach,Fintype.sum_prod_type]
      rw [he,he]
      refine (contract _ _ _).trans_eq ?_
      exact attach_change _ _ _ (fun z => (retain_law K hK z).nn) (fun z => (retain_law K hK z).norm)
    rw [retain_attach,attach_tv _ hw.nn]
    refine (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hδ h) (hw.nn h)).trans_eq ?_
    rw [← sum_mul,hw.norm,one_mul]
  exact (attach_change _ _ _ (fun h => (hQ h).nn) (fun h => (hQ h).norm)).le

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

def stages (p : I → X → ℝ) (P : (I → X) → J → A → ℝ) :=
  attach (independent p) (fun x => independent (P x))

theorem stages_law (p : I → X → ℝ) (P : (I → X) → J → A → ℝ)
    (hp : ∀ i, Law (p i)) (hP : ∀ x j, Law (P x j)) : Law (stages p P) := by
  have hn (x) := independent_law (P x) (hP x)
  refine ⟨fun z => mul_nonneg ((independent_law p hp).nn _) ((hn _).nn _),?_⟩
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [stages,attach,← mul_sum,(hn _).norm,mul_one]
  exact (independent_law p hp).norm

/-- Keep one choice of fine kernels for all projections and all
candidate coarse decoders. The input law need only admit the calibrated
joint estimate. No bound on the probability of replacement is used. -/
theorem repair_calibrated {Ω L M : Type} [Fintype Ω]
    {ρ p : Ω → ℝ} {h : Ω → H} {u : I → Ω → X} {v : J → Ω → A} {l : I → H → L}
    {r : J → (I → X) × H → M} {ε : ℝ} (hp : Law p) (hs : Calibrated ρ p h u v l r ε) :
    ∃ (F : I → L → X → ℝ) (G : J → M → A → ℝ),
      (∀ i, Version ρ (u i) (fun z => l i (h z)) (F i)) ∧
      (∀ j, Version ρ (v j) (fun z => r j ((fun i => u i z),h z)) (G j)) ∧
      ∀ (Y : Type) [Fintype Y] (f : I → X → Y)
        (q : H → I → Y → ℝ) (Q : H → (I → Y) → J → A → ℝ)
        (τ : ℝ) (force : H → (I → X) → (I → Y) → J → Prop) (w : H → ℝ),
        (∀ b i, Law (q b i)) → (∀ b y j, Law (Q b y j)) → 0 ≤ τ →
        let K := fun b => repair (fun i => F i (l i b)) (q b) f
          (fun x j => G j (r j (x,b))) (Q b) τ (force b)
        tv (push (retain K) (marginal p (fun z => (((fun j => v j z),(fun i => u i z)),h z))))
          (attach w (fun b => stages (q b) (Q b))) ≤
          ε + (Fintype.card I + Fintype.card J : ℝ) * τ + tv (marginal p h) w := by
  obtain ⟨F,G,hF,hG,he⟩ := hs
  refine ⟨F,G,hF,hG,?_⟩
  intro Y _ f q Q τ force w hq hQ hτ K
  let a b i := F i (l i b)
  let c b x j := G j (r j (x,b))
  have ha (b i) : Law (a b i) := ⟨(hF i).nn _,(hF i).norm _⟩
  have hc (b x j) : Law (c b x j) := ⟨(hG j).nn _,(hG j).norm _⟩
  have hw : Law (marginal p h) :=
    ⟨marginal_nonneg hp.nn h,(total p h).trans hp.norm⟩
  refine (retain_tv K _ (marginal p h) w (fun b => stages (a b) (c b)) _
    hw (fun b => repair_law _ _ _ _ _ _ _ (hq b) (hQ b))
    (fun b => stages_law _ _ (hq b) (hQ b))
    (δ := (Fintype.card I + Fintype.card J : ℝ) * τ) ?_).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  · intro b
    have he' := repair_tv (a b) (q b) f (c b) (Q b) τ (force b)
      (ha b) (hq b) (hc b) (hQ b) hτ (stages (a b) (c b))
    simpa only [stages,tv,sub_self,abs_zero,sum_const_zero,zero_div,zero_add] using he'
  simp only [tv,Fintype.sum_prod_type,marginal,Prod.mk.injEq,stages,attach,
    independent,a,c,mul_assoc,and_assoc] at he ⊢
  exact he

end UniversalClique.Selective
