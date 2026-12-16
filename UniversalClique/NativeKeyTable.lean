module

public import UniversalClique.NativeData
public import UniversalClique.SetupScores

/-!
# Native likelihood marks from the joint law of the keys

The zero copies have the actual joint law. Conditional on the same public
value, all probes are independent, each with its own key's marginal.
Probe row zero supplies the synthetic roles. The remaining rows are
positive copies at the ordinary roles. Every table entry is a rounded
likelihood on a subset of synthetic roles and at most two ordinary roles.
-/

@[expose] public section
noncomputable section

namespace UniversalClique

open Finset RelativeEntropy FiniteScore
open scoped Classical

namespace Native

abbrev KeyDraw (k t : ℕ) (X : Type) :=
  (X × (Fin k → X)) × (Fin (t+1) → Fin k → X)

/-- Omit a role, request its actual key, or request a positive copy. -/
abbrev Choice (t : ℕ) := Option (Option (Fin t))

abbrev KeyMark (D : Type) (t : ℕ) (Z : Type) :=
  Finset D → Choice t → Choice t → Z

instance keyMarkFintype (D : Type) [Fintype D] (t : ℕ) (Z : Type) [Fintype Z] :
    Fintype (KeyMark D t Z) := by
  let _ : Fintype (Choice t → Choice t → Z) := inferInstance
  unfold KeyMark
  infer_instance

variable {k t : ℕ} {D P X : Type}

/-- An unavailable zero copy is treated as an omitted endpoint. -/
def allowed (a : Bool) : Choice t → Choice t
  | some none => if a then some none else none
  | i => i

def keysAt (i : Fin k) (q : Choice t) : Finset (Fin k) :=
  if q.isSome then {i} else ∅

def atCopy (w : KeyDraw k t X) (i : Fin k) : Choice t → X
  | none => w.2 0 i
  | some none => w.1.2 i
  | some (some j) => w.2 j.succ i

def columns (e : P ⊕ D ↪ Fin k) (x y : P) (A : Finset D) (i j : Choice t) :
    Finset (Fin k) :=
  (A.map ⟨fun a => e (.inr a),fun _ _ h => Sum.inr.inj (e.injective h)⟩ ∪
    keysAt (e (.inl x)) i) ∪ keysAt (e (.inl y)) j

/-- The first endpoint has priority on the diagonal. -/
def copies (w : KeyDraw k t X) (e : P ⊕ D ↪ Fin k) (x y : P) (i j : Choice t) :
    X × (Fin k → X) :=
  (w.1.1,Function.update
    (Function.update (w.2 0) (e (.inl y)) (atCopy w (e (.inl y)) j))
    (e (.inl x)) (atCopy w (e (.inl x)) i))

theorem atCopy_local (w w' : KeyDraw k t X) (u : Fin k) (a : Bool) (i : Choice t)
    (hp : w.2 = w'.2) (hu : a = true → w.1.2 u = w'.1.2 u) :
    atCopy w u (allowed a i) = atCopy w' u (allowed a i) := by
  rcases i with _|(_|j)
  · simp [allowed,atCopy,hp]
  · cases a <;> simp [allowed,atCopy,hp,hu]
  · simp [allowed,atCopy,hp]

end Native

namespace FiniteSetup

open Native

variable {k : ℕ} {X : Type} [Fintype X] (v : FiniteSetup k X)
  (p : X → Fin k → X → ℝ) (t : ℕ)

def probed : KeyDraw k t X → ℝ :=
  ArmProduct.site (weights v.keyLaw)
    (fun z _ (r : Fin k → X) => ∏ i, p z.1 i (r i))

theorem probed_nn (hp : v.Marginals p) : ∀ z, 0 ≤ v.probed p t z :=
  ArmProduct.site_nn (weights_nn _) (fun _ _ _ => prod_nonneg fun _ _ => hp.nonneg _ _ _)

theorem probed_sum (hp : v.Marginals p) : ∑ z, v.probed p t z = 1 :=
  ArmProduct.site_sum (weights_sum _) (fun z _ => ArmProduct.prod_sum hp.norm z.1)

theorem probed_keys (hp : v.Marginals p) :
    marginal (v.probed p t) Prod.fst = weights v.keyLaw := by
  funext z
  rw [marginal,Fintype.sum_prod_type,sum_eq_single z]
  · simp only [ite_true,probed,ArmProduct.site,← mul_sum]
    rw [ArmProduct.prod_sum (p := fun x : X × (Fin k → X) =>
      fun _ : Fin (t+1) => fun r : Fin k → X => ∏ i, p x.1 i (r i))
      (fun x _ => ArmProduct.prod_sum hp.norm x.1),mul_one]
  · intro x _ hx
    simp [hx]
  · simp

variable {D P Z : Type} (e : P ⊕ D ↪ Fin k) (r : ℝ → Z)

def keyTable : Data (KeyDraw k t X) P (KeyMark D t Z) :=
  fun w x y a b A i j =>
    let i' := allowed a i
    let j' := if x = y then none else allowed b j
    r (ratio (v.reference p) (weights v.keyLaw) (observe (columns e x y A i' j'))
      (copies w e x y i' j'))

/-- All probe coordinates and the public value may be used freely.
Only enabled endpoints of this mark can supply an actual key. -/
theorem keyTable_local (w w' : KeyDraw k t X) (x y : P) (a b : Bool)
    (hz : w.1.1 = w'.1.1) (hp : w.2 = w'.2)
    (hx : a = true → w.1.2 (e (.inl x)) = w'.1.2 (e (.inl x)))
    (hy : b = true → w.1.2 (e (.inl y)) = w'.1.2 (e (.inl y))) :
    v.keyTable p t e r w x y a b = v.keyTable p t e r w' x y a b := by
  funext A i j
  have h : atCopy w (e (.inl y)) (if x = y then none else allowed b j) =
      atCopy w' (e (.inl y)) (if x = y then none else allowed b j) := by
    split
    · simp [atCopy,hp]
    exact atCopy_local _ _ _ _ _ hp hy
  simp only [keyTable,copies,hz,hp,h,atCopy_local _ _ _ _ i hp hx]

theorem likelihood_ratio {n d : ℕ} (s : Sample n d k) (A : Finset (Role n d))
    (z : X × (Fin k → X)) :
    v.likelihood n d p A (s,z) =
      ratio (v.reference p) (weights v.keyLaw) (observe (A.map s)) z := by
  let _ : Nonempty (Sample n d k) := ⟨s⟩
  unfold likelihood scores sampled ratio
  change marginal _ (tagView _) (s,observe (A.map s) z) /
    marginal _ (tagView _) (s,observe (A.map s) z) = _
  rw [tagged_marginal,tagged_marginal,mul_div_mul_left _ _ (by positivity)]

end FiniteSetup

end UniversalClique
