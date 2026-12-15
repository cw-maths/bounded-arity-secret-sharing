module

public import UniversalClique.ArrayRefresh
public import UniversalClique.RefreshAll

/-!
# The conditional law of a site outside the history

Each resampling leaves the reference singleton distribution invariant.
Refresh every arm and then average the still fresh vertex. This identifies
the law of the entire observed site, including the constant diagonal arm.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open Finset RelativeEntropy HistoryChain
open scoped Classical

variable {m : ℕ} {V A L : Type} [Fintype V] [Fintype A] [Fintype L]
    (b : Kernels m V A L) (v₀ : Fin m → V) (S : Finset (Fin m))

theorem single_test (i : Fin m) (hi : i ∉ S) (a : History m V A L)
    (ha : 0 < marginal b.law ((records m V A L).hist S) a)
    (g : Site m V A → ℝ) :
    (∑ w, (records m V A L).one b.law S i a w * g w.1) =
      ∑ v, b.w i v * ∑ x, (∏ k, b.posterior v₀ S i a v k (x k)) * g (v,x) := by
  let G (v : V) := ∑ x, (∏ k, b.posterior v₀ S i a v k (x k)) * g (v,x)
  have ht := refresh_all ((records m V A L).one b.law S i a)
    (fun w => w.1.1) (fun w => w.1.2) (b.posterior v₀ S i a)
    (b.posterior_sum v₀ S i hi a ha) (b.refresh_site v₀ S i hi a ha) g
  refine ht.trans ?_
  have hf := b.fresh_test S a ha ((records m V A L).inc S i) (fun w => G w.1.1)
    (fun v => G (v i)) (fun _ => rfl) (fun _ _ h => congrArg G (h i hi))
  refine hf.trans ?_
  unfold vertices
  rw [resample b.w b.w_sum i]
  simp only [Function.update_self, ← sum_mul, ← Fintype.prod_sum (κ := fun _ : Fin m => V) b.w,
    b.w_sum, prod_const_one, one_mul, G]

end UniversalClique.ArrayModel.Kernels
