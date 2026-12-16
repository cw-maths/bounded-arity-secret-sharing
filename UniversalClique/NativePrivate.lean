module

public import UniversalClique.NativeLocality
public import UniversalClique.Extraction

/-!
# Exact privacy after revealing a single native site

The public announcement and a whole native site can be released together
with the chosen message and that site's key. Fixing the role assignment
and a probe table indexed by the public value suffices for the pointwise
reduction to the privacy condition of the finite setup.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair ArrayModel Finset

variable {k t R d n D : ℕ} {P E X Z : Type} (e : P ⊕ E ↪ Fin k)
  (f : Slots n D ↪ Slots 1 R) (u : Assignment 1 R P)

def keyTargets : Fin n ↪ Fin k where
  toFun i := e (.inl (u (target f i)))
  inj' := by
    intro i j h
    have he := u.injective (Sum.inl.inj (e.injective h))
    exact congrArg Prod.snd (Sum.inl.inj (f.injective he))

def clique := univ.map (keyTargets e f u)

theorem clique_card : (clique e f u).card = n := by simp [clique]

theorem key_outside {x : Slots 1 R} (hx : ∀ i, x ≠ target f i) :
    e (.inl (u x)) ∉ clique e f u := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact hx i (u.injective (Sum.inl.inj (e.injective hi.symm)))

def probedSample (g : X → Fin (t+1) → Fin k → X) (w : RecordSpace k X) :
    Sample (KeyDraw k t X) P R := ((FiniteSetup.keyRecord w,g w.2.1),u)

variable [Fintype X] [Fintype E] [Fintype Z] [Inhabited Z]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)

local notation "M" => v.keyTable p t e r

set_option synthInstance.maxSize 4096 in
theorem key_private {δ : ℝ} (ha : v.Accurate δ) (hn : 2 ≤ n) (hd : d ≤ R) (hf : Placed d f)
    (l : ℕ) (i : Fin n) (g : X → Fin (t+1) → Fin k → X)
    (b : Kernels n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) (Cell (KeyMark E t Z))) :
    Private v.law Prod.fst (fun w =>
      let z := probedSample u g w
      (w.2.1,w.2.2.2 (clique e f u),actual e z (target f i),
        announced (history M hd f l) (vertices M hd f) (fun a => a false) (edges M f) Prod.fst z,
        (b.draw (vertices M hd f z) (edges M f z)).1 i)) := by
  let T := clique e f u
  let a := keyTargets e f u i
  have ht : 2 ≤ T.card := hn.trans_eq (clique_card e f u).symm
  have hi : a ∈ T := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨_,_,hal⟩ := ha.2
  apply ((hal T ht).2 a hi).of_factors
  intro w w' h
  let z := probedSample u g w
  let z' := probedSample u g w'
  have hh := congrArg Prod.fst h
  have hz := congrArg Prod.fst hh
  change w.2.1 = w'.2.1 at hz
  have hp : z.1.2 = z'.1.2 := congrArg g hz
  have hk (x) (hx : e (.inl (u x)) ∈ insert a Tᶜ) : actual e z x = actual e z' x :=
    congrFun (congrArg Prod.snd hh) ⟨_,hx⟩
  have ha' := hk (target f i) (mem_insert_self _ _)
  have hb (q) : actual e z (base hd q) = actual e z' (base hd q) :=
    hk _ (mem_insert_of_mem (mem_compl.mpr
      (key_outside e f u fun j hq => hf.disjoint hd q ⟨_,hq.symm⟩)))
  have ho (x : Index n D) (hx : Past l x) :
      actual e z (f (.inl x)) = actual e z' (f (.inl x)) := by
    refine hk _ (mem_insert_of_mem (mem_compl.mpr (key_outside e f u ?_)))
    intro j hj
    have he : x = live D j := Sum.inl.inj (f.injective hj)
    subst x
    obtain ⟨_,hh,_⟩ := hx
    cases hh
  exact Prod.ext hz (Prod.ext (congrArg Prod.snd h) (Prod.ext ha' (Prod.ext
    (key_announcement_local v p e r hd f (z := z) (z' := z') rfl hz hp hb ho)
    (key_site_local v p e r hd f (z := z) (z' := z') rfl hz hp hb i ha' b))))

end UniversalClique.Native
