module

public import UniversalClique.CompressSetup
public import UniversalClique.OutsideChannel
public import UniversalClique.PublicSelection

/-!
# A finite structural target for the remaining transfer

Use the same sampling rule and the same channel on the two secret
branches and on the split reference. The open construction concerns
only distributions of finite observations. Support and divergence
bounds follow here from the setup prices and data processing.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open ArrayModel

namespace FiniteSetup

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)

/-- The channel outputs a public value and an array. Its input omits
the secret bit. The identities concern the full joint distributions. -/
def Extracts (m : ℕ) (ε η : ℝ) : Prop :=
  ∃ (J W V A L : Type) (_ : Fintype J) (_ : Fintype W) (_ : Fintype V) (_ : Fintype A)
    (_ : Fintype L) (a : OutsideChannel k m X J (W × Outcome m V A L))
    (b : PublicTable m W V A L),
    b.Fits ε η ∧ a.refLaw v = b.jointRef ∧ ∀ s, a.law v s = b.joint s

theorem approximation {m : ℕ} {C δ ε η : ℝ} (hm : 2 ≤ m) (hc : 0 ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (ha : v.Accurate δ) (hw : v.setup.Within C)
    (he : v.Extracts m ε η) : Approximation m (4 * (2 * (C + 1))) ε η := by
  obtain ⟨J,W,V,A,L,_,_,_,_,_,a,b,hf,hr,hq⟩ := he
  obtain ⟨hd,hkl⟩ := a.cost v hm hc ha hw
  simp only [hr,hq] at hd hkl
  exact b.select hm (by positivity) hε hη hf hd hkl

end FiniteSetup

/-- OPEN. It suffices to construct the channel on finite records. The
allowed decoding error may depend on the number of keys, but must be
chosen before the finite alphabet and the law are given. -/
def ChannelExtraction : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ m : ℕ, 2 ≤ m → ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ δ : ℝ, 0 < δ ∧
      ∀ (X : Type) [Fintype X] [Nonempty X] (v : FiniteSetup k X),
        v.Accurate δ → v.setup.Within C → v.Extracts m ε η

theorem transfer_of_channels (h : ChannelExtraction) : FiniteTransfer := by
  intro C hc
  refine ⟨4 * (2 * ((C+1)+1)),by positivity,?_⟩
  intro m hm ε η hε hη
  obtain ⟨k₀,hk₀⟩ := h (C+1) (by positivity) m hm ε η hε hη
  refine ⟨k₀,?_⟩
  intro k hk u hi hw
  obtain ⟨δ,hδ,he⟩ := hk₀ k hk
  let γ := min δ (1/2)
  have hγ : 0 < γ := lt_min hδ (by norm_num)
  obtain ⟨X,inst,ne,v,ha,hv⟩ := Compression.finite_setup u hi hw hγ
  have had : v.Accurate δ := by
    obtain ⟨h₁,g,h₂,h₃⟩ := ha
    exact ⟨h₁,g,h₂.trans (min_le_left _ _),h₃⟩
  have hle : C + 2*γ ≤ C + 1 := by
    linarith only [show γ ≤ 1/2 from min_le_right _ _]
  have hw' : v.setup.Within (C+1) :=
    ⟨fun i j hij A hi hj => (hv.1 i j hij A hi hj).trans hle,
      fun T ht i A hi => (hv.2 T ht i A hi).trans hle⟩
  exact v.approximation hm (by positivity) hε hη had hw' (he X v had hw')

theorem average_of_channels (h : ChannelExtraction) : AverageGoal :=
  average_of_transfer (transfer_of_channels h)

theorem maximum_of_channels (h : ChannelExtraction) : MaximumGoal :=
  maximum_of_transfer (transfer_of_channels h)

end UniversalClique
