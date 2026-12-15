module

public import UniversalClique.Shuffle
public import UniversalClique.LevelSize

/-!
# Building a simultaneous helper plan from a successful sample

A signed vector with all coordinates strictly between zero and the
capacity has an unclipped prefix at every label. Removing one helper
and inserting one chosen helper realizes the prescribed residue even
if the removed and inserted labels are equal.
-/

@[expose] public section

namespace UniversalClique.Walk

open Finset

variable {k : ℕ}

theorem residue_succ (x : Helper k) (H : Finset (Helper k)) (hx : x ∉ H) :
    residue (insert x H) = residue H + x.1 := by
  apply Fin.ext
  change (∑ y ∈ insert x H, y.1.val) % modulus k =
    ((∑ y ∈ H, y.1.val) % modulus k + x.1.val) % modulus k
  rw [sum_insert hx, Nat.mod_add_mod, add_comm]

private theorem prefix_card (H : Finset (Helper k)) (c : Label k → ℤ)
    (hc : ∀ x, x ∈ H ↔ (x.2.val : ℤ) < c x.1)
    (hb : ∀ z, 0 ≤ c z ∧ c z ≤ 2 * (depth k : ℤ)) :
    (H.card : ℤ) = ∑ z, c z := by
  classical
  have eq : H = univ.filter (fun x : Helper k => (x.2.val : ℤ) < c x.1) := by
    ext x
    simp [hc]
  rw [eq]
  calc
    _ = ∑ x : Helper k, (if (x.2.val : ℤ) < c x.1 then (1 : ℤ) else 0) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ z, c z := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro z _
      have hz := hb z
      have hle : (c z).toNat ≤ 2 * depth k := by omega
      have hpre : univ.filter (fun x : Fin (2 * depth k) => (x.val : ℤ) < c z) =
          Prefix.first (2 * depth k) (c z).toNat := by
        ext x
        simp [Prefix.first]
      rw [← sum_filter, sum_const, hpre, Prefix.card_first hle, nsmul_eq_mul, mul_one]
      omega

/-- The next position at any label has an index in the physical bank.
Inserting it raises the clipped prefix length at exactly this label. -/
private theorem next_position (l : Label k → ℤ)
    (hl : ∀ z, 0 < l z ∧ l z < 2 * (depth k : ℤ)) (a : Label k) :
    ∃ x : Helper k, x.1 = a ∧ x ∉ fill l ∧
      insert x (fill l) = fill (fun z => l z + if a = z then 1 else 0) := by
  have ha := hl a
  let p : Fin (2 * depth k) := ⟨(l a).toNat, by omega⟩
  have hp : (p.val : ℤ) = l a := Int.toNat_of_nonneg ha.1.le
  refine ⟨(a,p), rfl, ?_, ?_⟩
  · simp [fill, hp]
  ext ⟨z,r⟩
  simp only [mem_insert, Prod.mk.injEq, fill, mem_filter, mem_univ, true_and]
  by_cases he : a = z
  · subst z
    simp only [true_and, ite_true, Fin.ext_iff]
    omega
  · simp [he, Ne.symm he]

private theorem one_bank (l c v : Label k → ℤ) (a u z : Label k)
    (hl : ∀ r, 0 < l r ∧ l r < 2 * (depth k : ℤ))
    (hlo : ∀ r, l r = c r - (if a = r then 1 else 0))
    (hhi : ∀ r, v r = c r + (if u = r then 1 else 0))
    (hres : residue (fill c) - a + u = z) :
    ∃ x : Helper k, x ∉ fill l ∧ x ∈ fill v ∧ residue (insert x (fill l)) = z := by
  let _ : NeZero (modulus k) := ⟨(modulus_pos k).ne'⟩
  obtain ⟨y, hy, hfy, he⟩ := next_position l hl a
  have hc : (fun r => l r + if a = r then 1 else 0) = c := by
    funext r
    rw [hlo r, sub_add_cancel]
  rw [hc] at he
  obtain ⟨x, hx, hfx, he'⟩ := next_position l hl u
  refine ⟨x, hfx, ?_, ?_⟩
  · have hsub : insert x (fill l) ⊆ fill v := by
      rw [he']
      apply fill_mono
      intro r
      rw [hhi r, hlo r]
      split_ifs <;> omega
    exact hsub (mem_insert_self _ _)
  · rw [← he, residue_succ y _ hfy, hy, add_sub_cancel_right] at hres
    rw [residue_succ x _ hfx, hx]
    exact hres


/-- The lower endpoint is common to all targets, and the two fresh helpers
for each target belong to its own coupled upper endpoint. -/
theorem plan_exists (i : Stage k) (w : ↥(good k)) :
    ∃ a : HelperPlan (canonicalCodec k), a.stage = i ∧ banks a.lower = endpoint i.val w.val ∧
      ∀ (j : Offset k) (T : Finset (Row k)),
        helper false (a.left j T) ∈ endpoint (i.val+1) (shuffle i j T w.val) ∧
        helper true (a.right j T) ∈ endpoint (i.val+1) (shuffle i j T w.val) := by
  let H := fun b => fill (level i.val w.val b)
  have hs (b : Bool) : (H b).card + 1 = threshold i := by
    have h := prefix_card (H b) (level i.val w.val b) (by simp [H, fill])
      (fun z => ⟨(level_bounds i w b z).1.le, (level_bounds i w b z).2.le⟩)
    have ht := level_size i w.val b
    omega
  have one (j : Offset k) (T : Finset (Row k)) (b : Bool) :
      ∃ x : Helper k, x ∉ H b ∧ x ∈ fill (level (i.val+1) (shuffle i j T w.val) b) ∧
        residue (insert x (H b)) = target j T b :=
    one_bank _ _ _ _ _ _ (level_bounds i w b) (level_lower i w.val b)
      (level_upper i j T w.val b) (shuffle_target i j T w.val b)
  choose f hf hmem hres using one
  have hits (j : Offset k) (T : Finset (Row k)) :
      canonicalCodec k (residue (insert (f j T false) (H false)),
        residue (insert (f j T true) (H true))) = (j,T) := by
    rw [hres, hres]
    exact (canonicalCodec k).apply_symm_apply (j, T)
  refine ⟨⟨i, H, fun j T => f j T false, fun j T => f j T true, hs,
    fun j T => hf j T false, fun j T => hf j T true, hits⟩, rfl, rfl, ?_⟩
  intro j T
  exact ⟨mem_union_left _ (mem_image_of_mem _ (hmem j T false)),
    mem_union_right _ (mem_image_of_mem _ (hmem j T true))⟩

end UniversalClique.Walk
