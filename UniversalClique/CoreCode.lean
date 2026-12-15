module

public import UniversalClique.Setup

/-!
# A finite code that preserves the observations on a chosen core

Encode each observation value represented on F by one fixed witness
in F. All other values share a single extra symbol. Equality of codes
then recovers equality of observations whenever one input belongs to F.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Compression

open scoped Classical

section

variable {Ω X : Type} (F : Finset Ω) (f : Ω → X)

def representative (x : X) : Option F :=
  if h : ∃ w : F, f w = x then some h.choose else none

def code (v : Ω) : Option F := representative F f (f v)

theorem code_eq {v w : Ω} (h : f v = f w) : code F f v = code F f w :=
  congrArg (representative F f) h

theorem code_reflect {w : Ω} (hw : w ∈ F) (v : Ω) :
    code F f v = code F f w → f v = f w := by
  have h : ∃ u : F, f u = f w := ⟨⟨w, hw⟩, rfl⟩
  unfold code representative
  rw [dite_eq_left h]
  split
  next e =>
    intro he
    exact e.choose_spec.symm.trans ((congrArg (fun z : F => f z) (Option.some.inj he)).trans
      h.choose_spec)
  · simp

end

variable {k : ℕ} (u : Setup k) (F : Finset u.Ω) (A : Finset (Fin k))

/-- Encode the public observation and each selected key separately. -/
def keys (v : u.Ω) : Option F × (A → Option F) :=
  (code F u.z v, fun i => code F (u.share i.val) v)

theorem keys_eq {v w : u.Ω} (h : u.givenKeys A v = u.givenKeys A w) :
    keys u F A v = keys u F A w := by
  refine Prod.ext (code_eq F u.z (congrArg Prod.fst h)) ?_
  funext i
  exact code_eq F (u.share i.val) (congrFun (congrArg Prod.snd h) i)

theorem keys_reflect {w : u.Ω} (hw : w ∈ F) (v : u.Ω) :
    keys u F A v = keys u F A w → u.givenKeys A v = u.givenKeys A w := by
  intro h
  refine Prod.ext (code_reflect F u.z hw v (congrArg Prod.fst h)) ?_
  funext i
  exact code_reflect F (u.share i.val) hw v (congrFun (congrArg Prod.snd h) i)

end UniversalClique.Compression
