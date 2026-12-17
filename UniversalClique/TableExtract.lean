module

public import UniversalClique.TableApply

/-!
# From one common experiment to extraction
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Grid Finset Replica TargetBits FiniteScore
open scoped Classical

/-- The sampling theorem uses abstract address alphabets. Their finite
enumerations agree with those at the chosen ordinal alphabet. -/
private theorem change_enum {Ω W H V F A L B G : Type}
    {o : Fintype Ω} {h₀ : Fintype H} {v₀ : Fintype V} {f₀ : Fintype F}
    {a₀ : Fintype A} {l₀ : Fintype L} {b₀ : Fintype B} {g₀ : Fintype G}
    {o' : Fintype Ω} {h₁ : Fintype H} {v₁ : Fintype V} {f₁ : Fintype F}
    {a₁ : Fintype A} {l₁ : Fintype L} {b₁ : Fintype B} {g₁ : Fintype G}
    {m : ℕ} {p : Ω → ℝ} {w : Ω → W} {h : W → H} {v : W → Fin m → V}
    {g : V → F} {y : W → ArmRepair.Pair m → ArmRepair.Mark A L}
    {pub : A → B} {dummy : A} {u : Ω → G} {δ : ℝ}
    (he : @ProbedModel Ω W H V F A L B G o h₀ v₀ f₀ a₀ l₀ b₀ g₀ m p w h v g y pub dummy u δ) :
    @ProbedModel Ω W H V F A L B G o' h₁ v₁ f₁ a₁ l₁ b₁ g₁ m p w h v g y pub dummy u δ := by
  rw [Subsingleton.elim o o',Subsingleton.elim h₀ h₁,Subsingleton.elim v₀ v₁,
    Subsingleton.elim f₀ f₁,Subsingleton.elim a₀ a₁,Subsingleton.elim l₀ l₁,
    Subsingleton.elim b₀ b₁,Subsingleton.elim g₀ g₁] at he
  exact he

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 500000 in
theorem Common.extracts {C δ τ ε ξ η : ℝ} {m : ℕ} {r : Reservoir}
    {test : PhysicalTests r.k r.X} (h : Common r test m τ ε) (hm : 2 ≤ m)
    (ha : r.v.Accurate δ) (hw : r.v.setup.Within C) (hτ : 0 ≤ τ)
    (ht : SymmetricTests test) (herr : AccurateTests r test m δ)
    (hsmall : 2*δ + 2*ε ≤ ξ/8)
    (hclose : 2*(2*ε + (Fintype.card (Fin m) + Fintype.card (Pairs m) : ℝ)*τ) + 3*ε ≤ η/4) :
    r.v.Extracts m ξ η := by
  obtain ⟨c,d,N,A,B,ρ,π,ψ,ι,hu,hd,s,D,hs,f,hf,l,hA,hcd,hB,hdN,hNs,_,hπ,hψ,
    hmodel,_,hmatch⟩ := h
  obtain ⟨n,h,F,ρ₀,U,a,O,e,b,j,g,L,hmax,hjg,hg,hL,hal,pos,ho,⟨σ,hz⟩,hjoint,hdrift⟩ := hmatch
  let mark := fun w x => (r.v.mixMark r.p b U ρ₀ w x,r.v.mixMark r.p b U ρ w x)
  exact sampled test hs f hf l a O U e b mark ι hu ρ σ hal pos ho hz
    (fun _ _ _ _ he => congrArg Prod.snd he) ht ((le_max_left _ _).trans_lt hmax)
    hjg hg hL hd hm ha hw hτ herr A B π ψ hπ hψ hA hcd hB hdN hNs (by simp)
    hjoint (change_enum hmodel) hdrift hsmall hclose

end UniversalClique.Native.Table
