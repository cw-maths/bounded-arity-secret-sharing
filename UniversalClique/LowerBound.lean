module

public import UniversalClique.TableExtract

/-!
# Superlinear one-bit secret sharing lower bounds

The two internal tolerances depend only on the requested errors and
the target count. The common experiment then supplies one threshold
for all finite alphabets and accurate setups. Compression and the
physical reduction transport the obstruction to the padded family.
-/

@[expose] public section

namespace UniversalClique

open Replica.TargetBits Native.Table

theorem channelExtraction : ChannelExtraction := by
  intro C hC m hm ξ η hξ hη
  let M : ℝ := Fintype.card (Fin m) + Fintype.card (Pairs m)
  have hM : 0 < M := by
    unfold M
    rw [Fintype.card_fin]
    have : 0 < m := by omega
    positivity
  let ε := min (ξ/32) (η/56)
  let τ := (η/16) / M
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hτ : 0 < τ := by unfold τ; positivity
  have hsmall : 2*ε + 2*ε ≤ ξ/8 := by
    linarith only [show ε ≤ ξ/32 from min_le_left _ _]
  have hclose : 2*(2*ε + M*τ) + 3*ε ≤ η/4 := by
    rw [show M*τ = η/16 from mul_div_cancel₀ _ hM.ne']
    linarith only [show ε ≤ η/56 from min_le_right _ _]
  obtain ⟨n,hn⟩ := finite_common hm hC hτ hε
  refine ⟨2*(n+1)+n,fun k hk => ⟨ε,hε,?_⟩⟩
  intro X inst ne v ha hw
  obtain ⟨p,hp,test,hs,ht,h⟩ := hn k hk X v ε hw ha
  exact h.extracts hm ha hw hτ.le hs ht hsmall hclose

theorem finiteTransfer : FiniteTransfer := transfer_of_channels channelExtraction

theorem cliqueObstruction : CliqueObstruction := obstruction_of_transfer finiteTransfer

/-- For every constant c, all sufficiently large members of the family
require total share entropy greater than c times the square of the size. -/
theorem averageLowerBound : AverageGoal := average_of_obstruction cliqueObstruction

/-- For every constant c, all sufficiently large members of the family
require some physical share of entropy greater than c times the size. -/
theorem maximumLowerBound : MaximumGoal := maximum_of_average averageLowerBound

end UniversalClique
