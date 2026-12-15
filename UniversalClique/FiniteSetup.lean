module

public import UniversalClique.Setup

/-!
# Finite records for the common setup

The public observation, each key and each message have a common finite
alphabet. The law is supported on full records. Privacy remains exact.
All decoders may fail only on one common event of small probability.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open BoundedArity Finset

abbrev RecordSpace (k : ℕ) (X : Type) :=
  Bool × X × (Fin k → X) × (Finset (Fin k) → X)

structure FiniteSetup (k : ℕ) (X : Type) where
  law : PMF (RecordSpace k X)
  fair : ∀ b : Bool, law.map Prod.fst b = 1 / 2

namespace FiniteSetup

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)

def setup : Setup k where
  Ω := RecordSpace k X
  countableΩ := inferInstance
  μ := v.law
  secret := Prod.fst
  fair := v.fair
  Alphabet := fun _ => X
  countableAlphabet := fun _ => inferInstance
  share := fun i z => z.2.2.1 i
  entropyFinite := pmfEntropy_ne_top _
  Public := X
  countablePublic := inferInstance
  z := fun z => z.2.1
  Message := fun _ => X
  countableMessage := fun _ => inferInstance
  msg := fun T z => z.2.2.2 T

def keyRecord (z : RecordSpace k X) : X × (Fin k → X) := (z.2.1,z.2.2.1)

def keyLaw := v.law.map keyRecord

/-- The good event is a mathematical witness. It is not supplied to any decoder. -/
def Accurate (ε : ℝ) : Prop :=
  Private v.law Prod.fst (v.setup.givenKeys univ) ∧
  ∃ good : RecordSpace k X → Bool, (v.law.map good false).toReal ≤ ε ∧
    ∀ T : Finset (Fin k), 2 ≤ T.card →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        ∃ d : X × X × X × X → Bool, ∀ z, good z = true →
          d (z.2.1, z.2.2.2 T, z.2.2.1 i, z.2.2.1 j) = z.1) ∧
      (∀ i ∈ T, Private v.law Prod.fst
        (fun z => (v.setup.givenKeys (insert i Tᶜ) z, z.2.2.2 T)))

end FiniteSetup

end UniversalClique
