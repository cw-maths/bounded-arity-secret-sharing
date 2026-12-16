module

public import UniversalClique.NativeDecoderProbesBits
public import UniversalClique.NativeExtendedPrivacy

/-!
# Decoder observations jointly with the native records

The positive-positive list together with the native announcement is
common to both branches and the split reference. Adding a whole native
site and its mixed decoder list preserves equality of the two branches.
No target key, assignment, message or raw probe has to be disclosed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy ArmRepair ArrayModel
open scoped Classical

set_option synthInstance.maxSize 4096

variable {k n d D R b c : ℕ} {P E X Z : Type} [Fintype X] [Inhabited Z]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ) (r : ℝ → Z)
  (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)
  (g : DecoderFamily n k R P E X) (h : Fin b → Fin t) (u : Fin c → Fin t)

def keyAnnouncement (y : Experiment k t R X P E × X) :
    Announcement n D d (KeyMark E t Z) :=
  let m := keyMarks v p t r P E
  announced (history m hd f l) (vertices m hd f) (fun x => x false) (edges m f) Prod.fst y.1

def probedPublic (y : Experiment k t R X P E × X) :=
  (keyAnnouncement v p t r hd f l y,publicBits f g h y)

def fromOutside (j : Selection P E k R) (z : X × X × (↥(outsiders hd f l j) → X))
    (w : FiniteSetup.Probes k t X) : Experiment k t R X P E × X :=
  label j (((z.2.1,fun i => if a : i ∈ outsiders hd f l j then z.2.2 ⟨i,a⟩ else w 0 i),w),z.1)

theorem probedPublic_eq :
    probedPublic v p t r hd f l g h =
      publicInputs hd f l (fun j z w => probedPublic v p t r hd f l g h
        (fromOutside t hd f l j z w)) := by
  funext y
  refine Prod.ext ?_ rfl
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  let s := (y.2,y.1.1.2.1.1,fun i : ↥(outsiders hd f l j) => y.1.1.2.1.2 i.val)
  let y' := fromOutside t hd f l j s y.1.1.2.2
  let z : Sample (KeyDraw k t X) P R := (y.1.1.2,j.2)
  let z' : Sample (KeyDraw k t X) P R := (y'.1.1.2,j.2)
  have he (x) (hx : j.1 (.inl (j.2 x)) ∈ outsiders hd f l j) :
      actual j.1 z x = actual j.1 z' x := by
    simp only [actual,z,z',y',fromOutside,label,dite_eq_left hx,s]
  exact key_announcement_local v p j.1 r hd f (z := z) (z' := z') rfl rfl rfl
    (fun a => he _ (outside_base hd f l j a)) (fun x hx => he _ (outside_row hd f l j x hx))

variable [Fintype E] [Fintype Z]
  (K : Announcement n D d (KeyMark E t Z) →
    Kernels n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) (Cell (KeyMark E t Z)))
  (i : Fin n)

def probedSite (y : Experiment k t R X P E × X) :=
  let m := keyMarks v p t r P E
  let a := keyAnnouncement v p t r hd f l y
  (probedPublic v p t r hd f l g h y,
    ((K a).draw (vertices m hd f y.1) (edges m f y.1)).1 i,siteBits f g u i y)

variable [Fintype P] [DecidableEq P] (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (hf : Placed d f) {δ : ℝ} (ha : v.Accurate δ) (hn : 2 ≤ n)

include ha hn

omit [Fintype Z] [DecidableEq P] in
theorem channel_probed_public (s : Bool) :
    let a := channel v p t hp hP hk hd f hf l
    marginal (a.law v s) (probedPublic v p t r hd f l g h) =
      marginal (a.refLaw v) (probedPublic v p t r hd f l g h) := by
  intro a
  rw [probedPublic_eq]
  exact channel_public hd f l v p t hp hP hk hf ha hn s _

theorem channel_probed_site :
    let a := channel v p t hp hP hk hd f hf l
    marginal (a.law v false) (probedSite v p t r hd f l g h u K i) =
      marginal (a.law v true) (probedSite v p t r hd f l g h u K i) := by
  intro a
  let F := fun w : Selection P E k R × X × FiniteSetup.Probes k t X × X × X ×
      Announcement n D d (KeyMark E t Z) × Site n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) =>
    ((w.2.2.2.2.2.1,positivePair f g h w.1 w.2.1 w.2.2.2.1 w.2.2.1),w.2.2.2.2.2.2,
      mixedPair f g u i w.1 w.2.1 w.2.2.2.1 w.2.2.1 w.2.2.2.2.1)
  let H := privateView (P := P) v p t r hd f l K i
  have hm (s : Bool) :
      marginal (a.law v s) (probedSite v p t r hd f l g h u K i) =
        marginal (marginal (a.law v s) H) F :=
    (funext (@marginal_comp _ _ _ _ _ (Classical.typeDecidableEq _) (a.law v s) H F)).symm
  rw [hm,hm]
  exact congrArg (fun q => marginal q F)
    (channel_private v p t r hd f l K i hp ha hn hf hP hk)

end UniversalClique.Native
