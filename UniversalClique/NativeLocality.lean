module

public import UniversalClique.NativeKeyTable
public import UniversalClique.NativeEdges

/-!
# Public and single-site views use only permitted keys

Fix the assignment of roles, the public value and all synthetic draws.
The public announcement uses only outsider keys. At a target, the
vertex and every outgoing arm additionally use that target's key.
These statements hold pointwise, even off the support of the setup.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair ArrayModel

variable {k t R d n D l : ℕ} {P E X Z : Type} [Fintype X]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (e : P ⊕ E ↪ Fin k) (r : ℝ → Z)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) {z z' : Sample (KeyDraw k t X) P R}

def actual (z : Sample (KeyDraw k t X) P R) (x : Slots 1 R) :=
  z.1.1.2 (e (.inl (z.2 x)))

variable (he : z.2 = z'.2) (hz : z.1.1.1 = z'.1.1.1) (hp : z.1.2 = z'.1.2)

local notation "M" => v.keyTable p t e r

include he hz hp

private theorem block_local (i j : Slots 1 R) (a b : Bool)
    (hi : a = true → actual e z i = actual e z' i)
    (hj : b = true → actual e z j = actual e z' j) :
    Agree M z z' i j a b := by
  simp only [actual,he] at hi hj
  unfold Agree
  rw [he]
  funext u w
  have hx := fun h => hi (Bool.and_eq_true u a |>.mp h).2
  have hy := fun h => hj (Bool.and_eq_true w b |>.mp h).2
  exact Prod.ext (v.keyTable_local p t e r _ _ _ _ _ _ hz hp hx hy)
    (v.keyTable_local p t e r _ _ _ _ _ _ hz hp hy hx)

variable (hb : ∀ a, actual e z (base hd a) = actual e z' (base hd a))

include hb

private theorem feature_local (x : Slots 1 R) (a : Bool)
    (hx : a = true → actual e z x = actual e z' x) :
    atSlot M hd z x a = atSlot M hd z' x a :=
  Prod.ext (block_local v p e r he hz hp x x a a hx hx) (funext fun b =>
    block_local v p e r he hz hp x (base hd b) a true hx (fun _ => hb b))

variable [Inhabited Z]

theorem key_announcement_local
    (ho : ∀ x, Past l x → actual e z (f (.inl x)) = actual e z' (f (.inl x))) :
    announced (history M hd f l) (vertices M hd f) (fun a => a false) (edges M f) Prod.fst z =
      announced (history M hd f l) (vertices M hd f) (fun a => a false) (edges M f) Prod.fst z' := by
  refine Prod.ext (history_eq M hd f l z z' ?_ ?_) (Prod.ext (funext fun i =>
    feature_local v p e r hd he hz hp hb (target f i) false (by simp)) ?_)
  · exact funext fun a => funext fun b =>
      block_local v p e r he hz hp _ _ true true (fun _ => hb a) (fun _ => hb b)
  · exact fun x hx => funext fun a =>
      feature_local v p e r hd he hz hp hb (f (.inl x)) a (fun _ => ho x hx)
  funext ij
  change (edges M f z ij).1.1 = (edges M f z' ij).1.1
  by_cases h : ij.1 < ij.2
  · simp only [edges,ite_eq_left h]
    exact congrFun (congrFun (block_local v p e r he hz hp (target f ij.1) (target f ij.2)
      false false (by simp) (by simp)) false) false
  simp only [edges,ite_eq_right h]

set_option synthInstance.maxSize 4096 in
theorem key_site_local [Fintype E] [Fintype Z] (i : Fin n)
    (hi : actual e z (target f i) = actual e z' (target f i))
    (b : Kernels n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) (Cell (KeyMark E t Z))) :
    (b.draw (vertices M hd f z) (edges M f z)).1 i =
      (b.draw (vertices M hd f z') (edges M f z')).1 i := by
  refine Prod.ext (funext fun a =>
    feature_local v p e r hd he hz hp hb (target f i) a (fun _ => hi)) ?_
  funext j
  by_cases h : i < j
  · simp only [Kernels.draw,ite_eq_left h,edges]
    have ht := block_local v p e r he hz hp (target f i) (target f j)
      true false (fun _ => hi) (by simp)
    exact Prod.ext (congrFun (congrFun ht false) false) (congrFun (congrFun ht true) false)
  by_cases h' : j < i
  · simp only [Kernels.draw,ite_eq_right h,ite_eq_left h',edges]
    have ht := block_local v p e r he hz hp (target f j) (target f i)
      false true (by simp) (fun _ => hi)
    exact Prod.ext (congrFun (congrFun ht false) false) (congrFun (congrFun ht false) true)
  simp only [Kernels.draw,ite_eq_right h,ite_eq_right h']

end UniversalClique.Native
