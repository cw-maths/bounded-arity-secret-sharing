module

public import UniversalClique.NativeDecoderProbes

/-!
# The complete joint observation as a function of the split inputs

The announcement, all vertices and edges, and the three decoder lists
can be evaluated without sampling any additional real keys. This is a
pointwise identity, so it applies to all tests in either branch and in
the split comparison, including tests involving every target at once.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy ArmRepair
open scoped Classical

variable {k n d D R b c : ℕ} {P E X Z : Type} [Fintype X] [Inhabited Z]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (r : ℝ → Z)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)
  (g : DecoderFamily n k R P E X) (h : Fin b → Fin t) (u : Fin c → Fin t)

abbrev JointObservation (n d D b c : ℕ) (S : Type) :=
  (Announcement n D d S × PublicBits n b) × (Fin n → Vertex d S) × (Pair n → Tile S) ×
    (Fin n → SiteBits n c) × PairBits n

def decoderJoint (y : Experiment k t R X P E × X) : JointObservation n d D b c (KeyMark E t Z) :=
  let m := keyMarks v p t r P E
  (probedPublic v p t r hd f l g h y,vertices m hd f y.1,edges m f y.1,fun i => siteBits f g u i y,
    pairBits f g y)

/-- The first probe row supplies arbitrary fillers on unused inputs. -/
def fromInputs (q : Selection P E k R) (a : Inputs hd f l X q) (w : FiniteSetup.Probes k t X) :
    Experiment k t R X P E × X :=
  let key := fun i => if h₁ : i ∈ selected f q then a.1 ⟨i,h₁⟩ else
    if h₂ : i ∈ outsiders hd f l q then a.2.2.2 ⟨i,h₂⟩ else w 0 i
  label q (((a.2.2.1,key),w),a.2.1)

def jointOnInputs (q : Selection P E k R) (a : Inputs hd f l X q) (w : FiniteSetup.Probes k t X) :=
  decoderJoint v p t r hd f l g h u (fromInputs t hd f l q a w)

private theorem joint_local (q : Selection P E k R) (y y' : KeyDraw k t X × X)
    (hm : y.2 = y'.2) (hz : y.1.1.1 = y'.1.1.1) (hw : y.1.2 = y'.1.2)
    (ha : ∀ i ∈ selected f q ∪ outsiders hd f l q, y.1.1.2 i = y'.1.1.2 i) :
    decoderJoint v p t r hd f l g h u (label q y) =
      decoderJoint v p t r hd f l g h u (label q y') := by
  let z : Sample (KeyDraw k t X) P R := (y.1,q.2)
  let z' : Sample (KeyDraw k t X) P R := (y'.1,q.2)
  let m := v.keyTable p t q.1 r
  have hb (a) : actual q.1 z (base hd a) = actual q.1 z' (base hd a) :=
    ha _ (mem_union_right _ (outside_base hd f l q a))
  have ht (i) : y.1.1.2 (selectedKey f q i).val = y'.1.1.2 (selectedKey f q i).val :=
    ha _ (mem_union_left _ (selectedKey f q i).property)
  have he (i j : Slots 1 R) (a b : Bool)
      (hi : actual q.1 z i = actual q.1 z' i) (hj : actual q.1 z j = actual q.1 z' j) :
      Agree m z z' i j a b := by
    funext _ _
    exact Prod.ext (v.keyTable_local p t q.1 r _ _ _ _ _ _ hz hw (fun _ => hi) (fun _ => hj))
      (v.keyTable_local p t q.1 r _ _ _ _ _ _ hz hw (fun _ => hj) (fun _ => hi))
  unfold decoderJoint probedPublic
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact key_announcement_local v p q.1 r hd f (z := z) (z' := z') rfl hz hw hb
      (fun x hx => ha _ (mem_union_right _ (outside_row hd f l q x hx)))
  · simp only [publicBits,label,hz,hm,hw]
  · funext i a
    exact Prod.ext (he (target f i) (target f i) a a (ht i) (ht i))
      (funext fun j => he (target f i) (base hd j) a true (ht i) (hb j))
  · funext ij
    by_cases hlt : ij.1 < ij.2
    · simp only [edges,ite_eq_left hlt]
      exact congrArg tile (he (target f ij.1) (target f ij.2) true true (ht ij.1) (ht ij.2))
    simp only [edges,ite_eq_right hlt]
  · funext i
    simp only [siteBits,label,Prod.mk.eta,hz,hm,hw,ht]
  · funext i j
    simp only [pairBits,rawTest,label,Prod.mk.eta,hz,hm,ht]

theorem jointOnInputs_eq (q : Selection P E k R) (y : KeyDraw k t X × X) :
    jointOnInputs v p t r hd f l g h u q
      (FiniteSetup.recoverTriple (selected f q) (outsiders hd f l q) y) y.1.2 =
      decoderJoint v p t r hd f l g h u (label q y) := by
  symm
  refine joint_local v p t r hd f l g h u q y _ rfl rfl rfl ?_
  intro i hi
  by_cases ht : i ∈ selected f q
  · simp only [FiniteSetup.recoverTriple,FiniteSetup.portion,dite_eq_left ht]
  have hb := (mem_union.mp hi).resolve_left ht
  simp only [FiniteSetup.recoverTriple,FiniteSetup.portion,dite_eq_right ht,dite_eq_left hb]

variable [Fintype P] [Fintype E] (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hf : Placed d f) (F : JointObservation n d D b c (KeyMark E t Z) → ℝ)

omit [Fintype P] [Fintype E] in
private theorem joint_test :
    (fun y => F (decoderJoint v p t r hd f l g h u y)) =
      testOnInputs hd f l (fun j a w => F (jointOnInputs v p t r hd f l g h u j a w)) := by
  funext y
  exact congrArg F (jointOnInputs_eq v p t r hd f l g h u (y.1.1.1,y.1.2) (y.1.1.2,y.2)).symm

theorem channel_ref_joint :
    let a := channel v p t hp hP hk hd f hf l
    (∑ y, a.refLaw v y * F (decoderJoint v p t r hd f l g h u y)) =
      probeMean hd f l p t (fun q => v.comparison (selected f q) (outsiders hd f l q))
        (fun q a w => F (jointOnInputs v p t r hd f l g h u q a w)) := by
  intro a
  have e := channel_ref_test hd f l v p t hp hP hk hf
    (fun q a w => F (jointOnInputs v p t r hd f l g h u q a w))
  rw [← joint_test] at e
  exact e

theorem channel_actual_joint {δ : ℝ} (ha : v.Accurate δ) (s : Bool) :
    let a := channel v p t hp hP hk hd f hf l
    (∑ y, a.law v s y * F (decoderJoint v p t r hd f l g h u y)) =
      probeMean hd f l p t (fun q => v.actual (selected f q) (outsiders hd f l q) s)
        (fun q a w => F (jointOnInputs v p t r hd f l g h u q a w)) := by
  intro a
  have e := channel_actual_test hd f l v p t hp hP hk hf ha s
    (fun q a w => F (jointOnInputs v p t r hd f l g h u q a w))
  rw [← joint_test] at e
  exact e

end UniversalClique.Native
