module

public import UniversalClique.SplitMixturePredictor
public import UniversalClique.TableAddress

/-!
# Reading the native table on the physical channel

Rotate the rows at ordinary keys and leave the synthetic keys alone.
The observation equality is pointwise, including for diagonal queries.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Finset FiniteScore FiniteSetup Replica
open scoped Classical

variable {n d k u t R : ℕ} {P E B X Z : Type}
    (σ : B ↪ Fin d × Fin n) (ι : B ↪ E) (hu : u ≤ t)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (q : Selection P E k R) (w : KeyDraw k t X) (m : X)
    (γ : B → Fin (u+1))

local notation "s" => restrictSample e q
local notation "z" => embedChannel e b (ordinaryOrder t) (label q (w,m))
local notation "W" => probeDraw ι (Prod.fst q) hu w γ
local notation "K" => subKeys ι (Prod.fst q)

private theorem ordinary_copy (x : Fin n) (p : P) (i : Choice u)
    (hx : s (.inl x) = q.1 (.inl p)) (hi : i.isSome) :
    z.2 (b (.inl x)) (i.join.map (fun r => (Fin.castLE hu r).castSucc)) =
      atCopy W (q.1 (.inl p)) i := by
  rcases i with _|(_|r)
  · cases hi
  · change w.1.2 (align b s (b (.inl x))) = w.1.2 (q.1 (.inl p))
    rw [align_apply,hx]
  let a := Fin.castLE hu r
  change w.2 ((ordinaryOrder t q (align b s (b (.inl x)))).symm a.castSucc)
    (align b s (b (.inl x))) = W.2 r.succ (q.1 (.inl p))
  rw [align_apply,hx,probeDraw_positive]
  have he := (ordinaryOrder t q (q.1 (.inl p))).symm_apply_eq.mpr
    (ordinaryOrder_succ t q p a).symm
  rw [he]

variable (x y : Fin n) (p₁ p₂ : P)
    (hx : restrictSample e q (.inl x) = q.1 (.inl p₁)) (hy : restrictSample e q (.inl y) = q.1 (.inl p₂))
    (hz : ∀ c, restrictSample e q (.inr (σ c)) = q.1 (.inr (ι c)))

include hx hy hz in
private theorem query_copy (A : Finset B) (i j : Choice u) (hd : x = y → j = none)
    (a : Role n d) (ha : a ∈ support σ x y A i j) :
    z.2 (b a) (row σ x y i j b hu γ (b a)) = (copies W K p₁ p₂ i j).2 (s a) := by
  change _ = Function.update (Function.update (W.2 0) (q.1 (.inl p₂))
    (atCopy W (q.1 (.inl p₂)) j)) (q.1 (.inl p₁)) (atCopy W (q.1 (.inl p₁)) i) (s a)
  rcases support_cases σ x y A i j hd ha with ⟨c,rfl⟩|⟨rfl,hi⟩|⟨rfl,hj,hne⟩
  · have hn (p : P) : q.1 (.inr (ι c)) ≠ q.1 (.inl p) := fun h => by cases q.1.injective h
    rw [row_synth,hz,Function.update_of_ne (hn p₁),Function.update_of_ne (hn p₂),
      probeDraw_synthetic]
    let a := Fin.castLE (Nat.succ_le_succ hu) (γ c)
    let l := align b s (b (.inr (σ c)))
    change w.2 ((ordinaryOrder t q l).symm a) l = _
    unfold l
    rw [align_apply,hz,ordinaryOrder_synthetic]
    rfl
  · rw [row,ite_eq_left rfl,hx,Function.update_self]
    exact ordinary_copy ι hu e b q w m γ x p₁ i hx hi
  have hn : s (.inl y) ≠ q.1 (.inl p₁) := by rw [← hx]; simp [hne]
  rw [row,ite_eq_right (by simp [hne]),ite_eq_left rfl,Function.update_of_ne hn,
    hy,Function.update_self]
  exact ordinary_copy ι hu e b q w m γ y p₂ j hy hj

include hx hy hz in
theorem query_observe (A : Finset B) (i j : Choice u) (hd : x = y → j = none) :
    (fun a => (addr σ x y A i j b hu γ ((align b s).symm a)).map
      (z.2 ((align b s).symm a))) =
      (observe ((support σ x y A i j).map s) (copies W K p₁ p₂ i j)).2 := by
  funext a
  have he : (align b s).symm a ∈ (support σ x y A i j).map b ↔
      a ∈ (support σ x y A i j).map s := by
    rw [mem_map,mem_map]
    exact exists_congr fun i => and_congr_right fun _ => by rw [Equiv.eq_symm_apply,align_apply]
  simp only [addr,he,observe]
  split
  · next h =>
      obtain ⟨c,hc,rfl⟩ := mem_map.mp h
      have ha : (align b s).symm (s c) = b c := by rw [Equiv.symm_apply_eq,align_apply]
      rw [ha,Option.map_some,query_copy σ ι hu e b q w m γ x y p₁ p₂ hx hy hz A i j hd c hc]
  · rfl

variable [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)

include hx hy hz in
theorem read_entry {U : Finset (Fin n)} (h₁ : x ∈ U) (h₂ : y ∈ U) (f g : Bool)
    (A : Finset B) (i j : Choice u) :
    Replica.read (fun _ => v.mixMark p b U r) false
      (addr σ x y A (allowed f i) (if x = y then none else allowed g j) b hu γ) z =
      some (multiTable ι q.1 hu v p r w p₁ p₂ f g γ A i j) := by
  have hxy : x = y ↔ p₁ = p₂ := by
    constructor
    · rintro rfl
      exact Sum.inl.inj (q.1.injective (hx.symm.trans hy))
    rintro rfl
    exact Sum.inl.inj ((restrictSample e q).injective (hx.trans hy.symm))
  let j' := if x = y then (none : Choice u) else allowed g j
  have hs := support_columns σ x y A (allowed f i) j' s ι q.1 p₁ p₂ hx hy hz
  have hj : j' = if p₁ = p₂ then none else allowed g j := by simp only [j',hxy]
  refine Eq.trans ?_ (multiTable_split ι q.1 hu v p r s U w p₁ p₂ f g γ A i j _
    (support_visible σ x y A (allowed f i) j' h₁ h₂) (hs.trans (by rw [hj])) m)
  let a := addr σ x y A (allowed f i) j' b hu γ
  change v.splitMark p s U r (w.1.1,m)
    (fun l => (a ((align b s).symm l)).map (z.2 ((align b s).symm l))) = _
  unfold a
  rw [query_observe σ ι hu e b q w m γ x y p₁ p₂ hx hy hz A _ j' (fun h => ite_eq_left h),hj]
  rfl

end UniversalClique.Native.Table
