module

public import UniversalClique.AssignmentRestriction
public import UniversalClique.NativeDecoderProbesReplica
public import UniversalClique.DecoderVersions
public import UniversalClique.PosteriorCoarse

/-!
# Moving the product predictors to the native target experiment

The native record contains every positive probe but keeps only target
zero copies. Completion at other zero copies is immaterial for any test
visible on the target block. The row order can depend on both assignments.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset RelativeEntropy
open scoped Classical

namespace FiniteScore

theorem Version.transfer {Ω Ω' H A : Type} [Fintype Ω] [Fintype Ω'] [Fintype A]
    {ρ : Ω → ℝ} {p : Ω' → ℝ} {x : Ω → A} {h : Ω → H} {G : H → A → ℝ}
    (hv : Version ρ x h G) (hp : ∀ z, 0 ≤ p z) (l : Ω' → Ω)
    (he : ∀ F : A → H → ℝ, (∑ z, p z * F (x (l z)) (h (l z))) =
      ∑ z, ρ z * F (x z) (h z)) :
    Version p (x ∘ l) (h ∘ l) G := by
  refine ⟨fun z hz => ?_,hv.nn,hv.norm⟩
  have hd := he (fun _ b => if b = h (l z) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at hd
  have hpos : 0 < marginal ρ h (h (l z)) :=
    lt_of_lt_of_eq (marginal_pos hp hz (h ∘ l)) hd
  have hs : ∃ y, 0 < (if h y = h (l z) then ρ y else 0) := by
    by_contra! hn
    exact hpos.not_ge (sum_nonpos fun y _ => hn y)
  obtain ⟨y,hy⟩ := hs
  split at hy
  next hb =>
    change G (h (l z)) = _
    rw [← hb,hv.agrees y hy]
    funext a
    have hn := he (fun a' b => if (a',b) = (a,h (l z)) then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at hn
    simp only [kernel,pred_atom_ratio,hb,Function.comp_apply,marginal,hd]
    apply congrArg (· / marginal ρ h (h (l z)))
    refine hn.symm.trans (sum_congr rfl fun w _ => ?_)
    by_cases hq : (x (l w),h (l w)) = (a,h (l z)) <;> simp only [hq,ite_true,ite_false]
  next => exact False.elim (lt_irrefl _ hy)

end FiniteScore

namespace Native

open Grid FiniteSetup

variable {n m d k R D t : ℕ} {P E X : Type}

private def rotateRows (π : RowOrder k t) : Equiv.Perm (SplitSpace k (t+1) X) where
  toFun z := (z.1,fun i c => z.2 i (c.map (π i)))
  invFun z := (z.1,fun i c => z.2 i (c.map (π i).symm))
  left_inv z := by
    refine Prod.ext rfl ?_
    funext i c
    cases c <;> simp
  right_inv z := by
    refine Prod.ext rfl ?_
    funext i c
    cases c <;> simp

private theorem rotate_mass (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (T : Finset (Fin k)) (π : RowOrder k t) (z : SplitSpace k (t+1) X) :
    v.repProduct p T (t+1) (rotateRows π z) = v.repProduct p T (t+1) z := by
  unfold repProduct Replica.product
  refine congrArg (v.repLatent T z.1 * ·) (prod_congr rfl fun i _ => ?_)
  exact Fintype.prod_equiv (Equiv.optionCongr (π i)) _ _ (fun c => by cases c <;> rfl)

variable (f : Slots m D ↪ Slots 1 R) (e : Layout n d R P E)
  (b : FiniteScore.Sample n d k) (π : Selection P E k R → RowOrder k t)

def embedTarget (z : TargetData f k t X P E) : MixSpace n d k (t+1) X :=
  ((restrictSample e z.1,z.2.2.2.1,z.2.2.1), fun i =>
    let j := align b (restrictSample e z.1) i
    fun c => match c with
      | none => if h : j ∈ selected f z.1 then z.2.1 ⟨j,h⟩ else z.2.2.2.1
      | some r => z.2.2.2.2 (π z.1 j r) j)

theorem embedTarget_zero (z : TargetData f k t X P E) (i : Fin k)
    (h : align b (restrictSample e z.1) i ∈ selected f z.1) :
    (embedTarget f e b π z).2 i none = z.2.1 ⟨_,h⟩ := by
  simp only [embedTarget,dite_eq_left h]

private def fromPhysical (s : FiniteScore.Sample n d k) (z : SplitSpace k (t+1) X) :
    MixSpace n d k (t+1) X := ((s,z.1),fun i => z.2 (align b s i))

variable (T : Finset (FiniteScore.Role n d))
  (he : ∀ j : Selection P E k R, T.map (restrictSample e j) = selected f j)

include he in
private theorem embed_agrees {r : ℕ} (F : MixSpace n d k (t+1) X → ℝ)
    (hF : Replica.VisibleInput (T.map b) r F) (j : Selection P E k R)
    (y : SplitSpace k (t+1) X) :
    F (embedTarget f e b π (productData f (j,y))) =
      F (fromPhysical b (restrictSample e j) (rotateRows (π j) y)) := by
  apply hF
  refine (Replica.display_eq _).mpr fun _ a ha => Prod.ext rfl ?_
  funext i
  change (a i).map _ = (a i).map _
  cases hi : a i with
  | none => rfl
  | some c =>
    cases c with
    | some r => rfl
    | none =>
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (ha.2 ((Replica.mem_zeros i).mpr hi))
      have hj : align b (restrictSample e j) (b x) ∈ selected f j := by
        rw [align_apply,← he j]
        exact mem_map.mpr ⟨x,hx,rfl⟩
      simp only [Option.map_some]
      rw [embedTarget_zero f e b π _ _ hj]
      rfl

variable [Fintype X] [Fintype P] [Fintype E] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (hP : 2 * (R+1) ≤ Fintype.card P)
  (hk : Fintype.card P + Fintype.card E ≤ k)

include he hP hk in
theorem targetProduct_mixed_test {r : ℕ} (F : MixSpace n d k (t+1) X → ℝ)
    (hF : Replica.VisibleInput (T.map b) r F) :
    (∑ z, targetProduct f v p t P E z * F (embedTarget f e b π z)) =
      ∑ z, v.mixProduct p b T (t+1) z * F z := by
  let H := fun s (z : SplitSpace k (t+1) X) => F (fromPhysical b s z)
  have hm := v.mixProduct_test p b T (t+1) H
  have hinv (z : MixSpace n d k (t+1) X) : H z.1.1 (toPhysical b z) = F z := by
    simp [H,toPhysical,fromPhysical]
  simp_rw [hinv] at hm
  rw [targetProduct_test,hm,← selection_restriction e hP hk]
  refine sum_congr rfl fun j _ => congrArg ((Fintype.card (Selection P E k R) : ℝ)⁻¹ * ·) ?_
  rw [he j]
  refine Fintype.sum_equiv (rotateRows (π j)) _ _ fun y => ?_
  rw [rotate_mass,embed_agrees f e b π T he F hF]

include he hP hk in
theorem targetProduct_mixed_version {r : ℕ} {H A : Type} [Fintype A]
    {x : MixSpace n d k (t+1) X → A} {h : MixSpace n d k (t+1) X → H} {G : H → A → ℝ}
    (hp : v.Marginals p) (hx : Replica.VisibleInput (T.map b) r x)
    (hh : Replica.VisibleInput (T.map b) r h)
    (hv : FiniteScore.Version (v.mixProduct p b T (t+1)) x h G) :
    FiniteScore.Version (targetProduct f v p t P E)
      (x ∘ embedTarget f e b π) (h ∘ embedTarget f e b π) G := by
  apply hv.transfer (targetProduct_nn f v p t hp)
  intro F
  exact targetProduct_mixed_test f e b π T he v p hP hk (r := r) (fun z => F (x z) (h z))
    (fun z w hz => congrArg₂ F (hx z w hz) (hh z w hz))

end Native

end UniversalClique
