module

public import UniversalClique.NativeChannel
public import UniversalClique.NativeProbeLaw

/-!
# Exact singleton privacy for the sampled channel

The private view includes both role assignments, the original public
value, every probe, the message, one actual target key, the public native
announcement and that site's entire native record. Equality holds after
mixing the assignments, with the actual conditional law of the probes.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair ArrayModel Finset RelativeEntropy
open scoped Classical

abbrev Announcement (n D d : ℕ) (S : Type) :=
  Announced n (Outside n D (Display d S)) (Feature d S) (Cell S)

variable {k n d D R : ℕ} {P E X Z : Type}
    [Fintype X] [Fintype E] [Fintype Z] [Inhabited Z]
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (t : ℕ)
    (r : ℝ → Z) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)


set_option synthInstance.maxSize 4096

variable (b : Announcement n D d (KeyMark E t Z) →
  Kernels n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) (Cell (KeyMark E t Z))) (i : Fin n)

def privateView (y : Experiment k t R X P E × X) :
    Selection P E k R × X × FiniteSetup.Probes k t X × X × X × Announcement n D d (KeyMark E t Z) ×
      Site n (Vertex d (KeyMark E t Z)) (Arm (KeyMark E t Z)) :=
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  let m := keyMarks v p t r P E
  let c := announced (history m hd f l) (vertices m hd f) (fun x => x false) (edges m f)
    Prod.fst y.1
  (j,y.1.1.2.1.1,y.1.1.2.2,y.2,y.1.1.2.1.2 (keyTargets j.1 f j.2 i),c,
    ((b c).draw (vertices m hd f y.1) (edges m f y.1)).1 i)

variable {δ : ℝ} (hp : v.Marginals p) (ha : v.Accurate δ) (hn : 2 ≤ n) (hf : Placed d f)

include hp ha hn hf

theorem component_private (j : Selection P E k R) :
    let T := selected f j
    let B := outsiders hd f l j
    let H := privateView v p t r hd f l b i ∘ label j
    marginal (FiniteScore.push (v.extend p t T B) (v.actual T B false)) H =
      marginal (FiniteScore.push (v.extend p t T B) (v.actual T B true)) H := by
  let T := selected f j
  let B := outsiders hd f l j
  let a : T := ⟨keyTargets j.1 f j.2 i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have ht : 2 ≤ T.card := hn.trans_eq (clique_card j.1 f j.2).symm
  apply v.extend_private p t T B hp ha ht (selected_disjoint hd f l j hf) a
  intro y y' h
  let z : Sample (KeyDraw k t X) P R := (y.1,j.2)
  let z' : Sample (KeyDraw k t X) P R := (y'.1,j.2)
  have hg := congrArg Prod.snd h
  change z.1.2 = z'.1.2 at hg
  have hh := congrArg Prod.fst h
  have hi : actual j.1 z (target f i) = actual j.1 z' (target f i) := congrArg Prod.fst hh
  have hm : y.2 = y'.2 := congrArg Prod.fst (congrArg Prod.snd hh)
  have he := congrArg Prod.snd (congrArg Prod.snd hh)
  have hz := congrArg Prod.fst he
  change z.1.1.1 = z'.1.1.1 at hz
  have hk (x) (hx : j.1 (.inl (j.2 x)) ∈ B) : actual j.1 z x = actual j.1 z' x :=
    congrFun (congrArg Prod.snd he) ⟨_,hx⟩
  have hb := fun q => hk _ (outside_base hd f l j q)
  have hc := key_announcement_local v p j.1 r hd f (z := z) (z' := z') rfl hz hg hb
    (fun x hx => hk _ (outside_row hd f l j x hx))
  refine Prod.ext rfl (Prod.ext hz (Prod.ext hg (Prod.ext hm (Prod.ext hi (Prod.ext hc ?_)))))
  let m := v.keyTable p t j.1 r
  let c := announced (history m hd f l) (vertices m hd f) (fun x => x false) (edges m f) Prod.fst
  change ((b (c z)).draw (vertices m hd f z) (edges m f z)).1 i =
    ((b (c z')).draw (vertices m hd f z') (edges m f z')).1 i
  change c z = c z' at hc
  rw [hc]
  exact key_site_local v p j.1 r hd f (z := z) (z' := z') rfl hz hg hb i hi _

theorem channel_private [Fintype P] [DecidableEq P]
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k) :
    let a := channel v p t hp hP hk hd f hf l
    marginal (a.law v false) (privateView v p t r hd f l b i) =
      marginal (a.law v true) (privateView v p t r hd f l b i) :=
  mix_project (fun j => v.actual (selected f j) (outsiders hd f l j) false)
    (fun j => v.actual (selected f j) (outsiders hd f l j) true)
    (fun j => v.extend p t (selected f j) (outsiders hd f l j)) _
    (component_private v p t r hd f l b i hp ha hn hf)

end UniversalClique.Native
