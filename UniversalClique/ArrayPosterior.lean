module

public import UniversalClique.ArrayPool
public import UniversalClique.ArrayColumns

/-!
# A single arm facing a history

When the other endpoint was observed, use the conditional arm law given
its exposed arm. The marginal at the exposed endpoint is independent
of the vertex at the new site. Other arms retain their original laws.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (v₀ : Fin m → V) (S : Finset (Fin m))

def posterior (i : Fin m) (a : History m V A L) (v : V) (k : Fin m) (x : A) : ℝ :=
  if k ∈ S then
    (∑ l, b.oriented k i (summary v₀ a k) v (((a.1 k).map (fun z => z.2 i)).getD b.dummy, x, l)) /
      b.p k i (summary v₀ a k) (((a.1 k).map (fun z => z.2 i)).getD b.dummy)
  else b.armLaw i k v x

theorem posterior_nn (i : Fin m) (a : History m V A L) (v : V) (k : Fin m) (x : A) :
    0 ≤ b.posterior v₀ S i a v k x := by
  unfold posterior
  split
  · exact div_nonneg (sum_nonneg fun _ _ => b.oriented_nn _ _ _ _ _) (b.p_nn _ _ _ _)
  · exact b.armLaw_nn _ _ _ _

theorem exposed_pos (i : Fin m) (hi : i ∉ S) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist S) a) (k : Fin m) (hk : k ∈ S) :
    0 < b.p k i (summary v₀ a k) (((a.1 k).map (fun z => z.2 i)).getD b.dummy) := by
  let e (u : Fin m) : Unit ↪ Fin m := ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := b.column_support v₀ S (e i) (e k) (fun _ _ he => hi ((show i = k from he).symm ▸ hk)) a ha ()
  simp only [BankKernel.near, Fintype.prod_unique] at h
  change 0 < (if k ∈ S then b.p k i (summary v₀ a k) (((a.1 k).map
    (fun z => z.2 i)).getD b.dummy) else _) at h
  rwa [ite_eq_left hk] at h

theorem posterior_sum (i : Fin m) (hi : i ∉ S) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist S) a) (v : V) (k : Fin m) :
    ∑ x, b.posterior v₀ S i a v k x = 1 := by
  by_cases hk : k ∈ S
  · have hne : k ≠ i := fun he => hi (he ▸ hk)
    simp only [posterior, ite_eq_left hk, div_eq_mul_inv, ← sum_mul, b.oriented_left k i hne,
      mul_inv_cancel₀ (b.exposed_pos v₀ S i hi a ha k hk).ne']
  · simp only [posterior, ite_eq_right hk, b.armLaw_sum]

end UniversalClique.ArrayModel.Kernels
