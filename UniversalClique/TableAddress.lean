module

public import UniversalClique.MultiProbe
public import UniversalClique.OutsideBridge

/-!
# Replica addresses for a multiple-probe table

An address uses the fixed template injection. Its support can be
transported by the random physical injection without disclosing it.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Finset FiniteScore Replica FiniteSetup
open scoped Classical

variable {n d u k t : ℕ} {B E P : Type} (σ : B ↪ Fin d × Fin n)
    (x y : Fin n) (A : Finset B) (i j : Choice u)

def synth : B ↪ Role n d :=
  ⟨fun b => Sum.inr (σ b), fun _ _ h => σ.injective (Sum.inr.inj h)⟩

def endpoint (d : ℕ) (x : Fin n) (i : Choice u) : Finset (Role n d) :=
  if i.isSome then {.inl x} else ∅

def support : Finset (Role n d) :=
  (A.map (synth σ) ∪ endpoint d x i) ∪ endpoint d y j

theorem support_visible {U : Finset (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    Visible U d (support σ x y A i j) := by
  have hs : ordinary (support σ x y A i j) ⊆ {x,y} := by
    intro z hz
    rw [mem_ordinary,support,mem_union,mem_union] at hz
    rcases hz with (ha|ha)|ha
    · obtain ⟨b,_,he⟩ := mem_map.mp ha
      cases he
    · unfold endpoint at ha
      split at ha
      · exact mem_insert.mpr (.inl (Sum.inl.inj (mem_singleton.mp ha)))
      · simp at ha
    unfold endpoint at ha
    split at ha
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (Sum.inl.inj (mem_singleton.mp ha))))
    · simp at ha
  exact ⟨fun a ha => (mem_insert.mp (hs ha)).elim (fun h => h.symm ▸ hx) (fun h => (mem_singleton.mp h).symm ▸ hy),(card_le_card hs).trans (card_le_two),fun r _ _ => r.isLt⟩

theorem support_columns (s : FiniteScore.Sample n d k) (ι : B ↪ E) (e : AssignmentKeys P E k)
    (p q : P) (hx : s (.inl x) = e (.inl p)) (hy : s (.inl y) = e (.inl q))
    (hz : ∀ b, s (.inr (σ b)) = e (.inr (ι b))) :
    (support σ x y A i j).map s = columns (subKeys ι e) p q A i j := by
  have he : (synth σ).trans s =
      (⟨fun b => subKeys ι e (.inr b),fun _ _ h =>
        Sum.inr.inj ((subKeys ι e).injective h)⟩ : B ↪ Fin k) :=
    Function.Embedding.ext hz
  rw [support,columns,map_union,map_union,map_map,he]
  have h (z : Fin n) (w : P) (a : Choice u) (hw : s (.inl z) = e (.inl w)) :
      (endpoint d z a).map s = keysAt (subKeys ι e (.inl w)) a := by
    simp only [endpoint,keysAt]
    split
    · rw [map_singleton,hw]; rfl
    · exact map_empty _
  rw [h x p i hx,h y q j hy]

variable (b : FiniteScore.Sample n d k) (hu : u ≤ t) (γ : B → Fin (u+1))

def row (a : Fin k) : Option (Fin (t+1)) :=
  if a = b (.inl x) then i.join.map (fun r => (Fin.castLE hu r).castSucc)
  else if a = b (.inl y) then j.join.map (fun r => (Fin.castLE hu r).castSucc)
  else some (Function.extend ((synth σ).trans b)
    (fun z => Fin.castLE (Nat.succ_le_succ hu) (γ z)) (fun _ => (0 : Fin (t+1))) a)

def addr : Address (Fin k) (t+1) :=
  fun a => if a ∈ (support σ x y A i j).map b then some (row σ x y i j b hu γ a) else none

theorem row_synth (z : B) :
    row σ x y i j b hu γ (b (.inr (σ z))) =
      some (Fin.castLE (Nat.succ_le_succ hu) (γ z)) := by
  rw [row,ite_eq_right (by simp),ite_eq_right (by simp)]
  exact congrArg some (((synth σ).trans b).injective.extend_apply _ _ z)

theorem addr_old {r : ℕ} (hr : u < r) : Old r (addr σ x y A i j b hu γ) := by
  intro a l hl
  unfold addr at hl
  split at hl
  · next ha =>
      obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
      have he := Option.some.inj hl
      rw [support,mem_union,mem_union] at hz
      rcases hz with (hz|hz)|hz
      · obtain ⟨w,_,rfl⟩ := mem_map.mp hz
        rw [show synth σ w = .inr (σ w) from rfl,row_synth] at he
        rw [← Option.some.inj he]
        exact lt_of_lt_of_le (γ w).isLt hr
      · unfold endpoint at hz
        split at hz
        · rw [mem_singleton.mp hz,row,ite_eq_left rfl] at he
          obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp he
          exact v.isLt.trans hr
        · simp at hz
      unfold endpoint at hz
      split at hz
      · rw [mem_singleton.mp hz,row,ite_eq_left (rfl : b (.inl y) = b (.inl y))] at he
        split at he
        all_goals
          obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp he
          exact v.isLt.trans hr
      · simp at hz
  · cases hl

/-- The second endpoint is omitted on a diagonal query. -/
theorem support_cases (hd : x = y → j = none) {a : Role n d}
    (ha : a ∈ support σ x y A i j) :
    (∃ z, a = .inr (σ z)) ∨ (a = .inl x ∧ i.isSome) ∨
      (a = .inl y ∧ j.isSome ∧ y ≠ x) := by
  rw [support,mem_union,mem_union] at ha
  rcases ha with (ha|ha)|ha
  · obtain ⟨z,_,rfl⟩ := mem_map.mp ha
    exact .inl ⟨z,rfl⟩
  · unfold endpoint at ha
    split at ha
    · next h => exact .inr (.inl ⟨mem_singleton.mp ha,h⟩)
    · simp at ha
  unfold endpoint at ha
  split at ha
  · next h =>
      refine .inr (.inr ⟨mem_singleton.mp ha,h,fun e => ?_⟩)
      simp [hd e.symm] at h
  · simp at ha

theorem addr_zeros (hd : x = y → j = none) {T : Finset (Role n d)}
    (hx : i = some none → Sum.inl x ∈ T) (hy : j = some none → Sum.inl y ∈ T) :
    zeros (addr σ x y A i j b hu γ) ⊆ T.map b := by
  intro a ha
  have he := (mem_filter.mp ha).2
  unfold addr at he
  split at he
  · next hm =>
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hm
      have hr := Option.some.inj he
      apply (mem_map' b).mpr
      rcases support_cases σ x y A i j hd hz with ⟨c,rfl⟩|⟨rfl,hi⟩|⟨rfl,hj,hne⟩
      · rw [row_synth] at hr
        cases hr
      · rw [row,ite_eq_left rfl] at hr
        apply hx
        rcases i with _|(_|z)
        · cases hi
        · rfl
        · cases hr
      rw [row,ite_eq_right (by simp [hne]),ite_eq_left rfl] at hr
      apply hy
      rcases j with _|(_|z)
      · cases hj
      · rfl
      · cases hr
  · cases he

end UniversalClique.Native.Table
