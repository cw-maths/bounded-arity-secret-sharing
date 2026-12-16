module

public import UniversalClique.TableRead

/-!
# Representing every short visible query by an array entry

Use all synthetic positions of the short panel. Complete the set of
ordinary positions to two distinct endpoints, omitting the extra ones
in the query itself. No zero key at a synthetic position is required.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Finset FiniteScore FiniteSetup Replica
open scoped Classical

variable {n d k u t L : ℕ} {X Z : Type} (b : FiniteScore.Sample n d k)
    (U : Finset (Fin n)) (a : Address (Fin k) (t+1))

def domain := univ.filter fun i => (a i).isSome

theorem missing [Fintype X] (v : FiniteSetup k X) (p : X → Fin k → X → ℝ)
    (r : ℝ → Z) (h : ¬ ∃ S, Visible U d S ∧ S.map b = domain a)
    (z : MixSpace n d k (t+1) X) (f : Bool) :
    Replica.read (fun _ => v.mixMark p b U r) f a z = none := by
  unfold Replica.read mixMark splitMark
  apply ite_eq_right
  rintro ⟨S,hS,he⟩
  refine h ⟨S,hS,?_⟩
  ext i
  let π := align b z.1.1
  have hh : i ∈ S.map b ↔ π i ∈ S.map z.1.1 := by
    rw [mem_map,mem_map]
    exact exists_congr fun j => and_congr_right fun _ => by
      rw [← show π (b j) = _ from align_apply b z.1.1 j,π.injective.eq_iff]
  rw [hh,he]
  simp [π,domain]

variable (hu : u ≤ t) (hL : L ≤ u) (ha : Old L a)

include hL ha in
private theorem ordinary_choice (i : Fin k) (f : Bool) (hf : a i = some none → f = true) :
    ∃ q : Choice u, allowed f q = q ∧ q.isSome = (a i).isSome ∧
      ((a i).isSome → some (q.join.map (fun r => (Fin.castLE hu r).castSucc)) = a i) := by
  cases he : a i with
  | none => exact ⟨none,rfl,rfl,by simp⟩
  | some w =>
    cases w with
    | none => exact ⟨some none,by simp [allowed,hf he],rfl,fun _ => rfl⟩
    | some r =>
      exact ⟨some (some ⟨r.val,(ha i r he).trans_le hL⟩),rfl,rfl,fun _ => rfl⟩

include hL ha in
private theorem synth_choice (i : Fin k) (hi : a i ≠ some none) :
    ∃ r : Fin (u+1), (a i).isSome →
      some (some (Fin.castLE (Nat.succ_le_succ hu) r)) = a i := by
  cases he : a i with
  | none => exact ⟨0,by simp⟩
  | some w =>
    cases w with
    | none => exact (hi he).elim
    | some r => exact ⟨⟨r.val,(ha i r he).trans_le (hL.trans u.le_succ)⟩,fun _ => rfl⟩

include hL ha in
theorem represent (hU : 2 ≤ U.card) (flag : Fin n → Bool)
    (hf : ∀ i, a (b (.inl i)) = some none → flag i = true)
    (hs : ∀ z, a (b (.inr z)) ≠ some none)
    (h : ∃ S, Visible U d S ∧ S.map b = domain a) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
      ∃ (A : Finset (Fin d × Fin n)) (i j : Choice u) (γ : Fin d × Fin n → Fin (u+1)),
        addr (Function.Embedding.refl _) x y A (allowed (flag x) i) (allowed (flag y) j)
          b hu γ = a := by
  obtain ⟨S,hS,he⟩ := h
  obtain ⟨pair,hsub,hle,hcard⟩ := exists_subsuperset_card_eq hS.1 hS.2.1 hU
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
  let A := univ.filter fun z => Sum.inr z ∈ S
  have mem (z) : (a (b z)).isSome ↔ z ∈ S := by
    rw [← mem_map' b,he]
    simp [domain]
  obtain ⟨i,hi,hi',hi''⟩ := ordinary_choice a hu hL ha _ _ (hf x)
  obtain ⟨j,hj,hj',hj''⟩ := ordinary_choice a hu hL ha _ _ (hf y)
  choose γ hγ using fun z => synth_choice a hu hL ha _ (hs z)
  refine ⟨x,hle (by simp),y,hle (by simp),hxy,A,i,j,γ,?_⟩
  rw [hi,hj]
  let σ := Function.Embedding.refl (Fin d × Fin n)
  have supp : support σ x y A i j = S := by
    ext z
    cases z with
    | inr z =>
      simp [support,endpoint,A,synth,σ,apply_ite (fun s : Finset (Role n d) => Sum.inr z ∈ s)]
    | inl z =>
      have hm : (Sum.inl z : Role n d) ∈ A.map (synth σ) ↔ False := by simp [synth]
      rw [support,mem_union,mem_union,hm,false_or]
      have ep (r : Fin n) (c : Choice u) (hc : c.isSome = (a (b (.inl r))).isSome) :
          Sum.inl z ∈ endpoint d r c ↔ z = r ∧ Sum.inl r ∈ S := by
        unfold endpoint
        rw [hc]
        split
        · next h => simp [(mem _).mp h]
        next h => simp [mt (mem _).mpr h]
      rw [ep _ _ hi',ep _ _ hj']
      constructor
      · rintro (⟨rfl,hz⟩|⟨rfl,hz⟩) <;> exact hz
      intro hz
      have hz' := hsub ((mem_ordinary z).mpr hz)
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with rfl|rfl
      · exact .inl ⟨rfl,hz⟩
      · exact .inr ⟨rfl,hz⟩
  funext w
  unfold addr
  rw [supp]
  split
  · next hw =>
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
      have hv := (mem z).mpr hz
      cases z with
      | inr z => exact (congrArg some (row_synth σ x y i j b hu γ z)).trans (hγ z hv)
      | inl z =>
        have hz' := hsub ((mem_ordinary z).mpr hz)
        simp only [mem_insert,mem_singleton] at hz'
        rcases hz' with rfl|rfl
        · rw [row,ite_eq_left rfl]; exact hi'' hv
        rw [row,ite_eq_right (by simp [hxy.symm]),ite_eq_left rfl]
        exact hj'' hv
  next hw =>
    rw [he] at hw
    symm; simpa [domain] using hw

end UniversalClique.Native.Table
