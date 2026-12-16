module

public import UniversalClique.MultiProjection
public import UniversalClique.PublicLimit

/-!
# Visibility and privacy with multiple synthetic probes

The native announcement is a public input for the posterior estimate.
One target may additionally see its full native site, the assignment,
the raw probes, the message and its own zero key without leaking the bit.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair ArrayModel RelativeEntropy Finset
open scoped Classical

variable {n k t u R D d : ℕ} {P E X Z B : Type} [Fintype X] [Inhabited Z]
    (ι : B ↪ E) (hu : u ≤ t)
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)
    (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)

local notation "M" => multiMarks ι hu v p r P
local notation "S" => MultiMark B u Z

def multiAnnouncement (y : Experiment k t R X P E × X) : Announcement n D d S :=
  announced (history M hd f l) (vertices M hd f) (fun x => x false) (edges M f) Prod.fst y.1

theorem multi_public :
    PublicOn hd f l (multiAnnouncement (P := P) ι hu v p r hd f l) := by
  refine ⟨fun j x w => multiAnnouncement ι hu v p r hd f l (fromOutside t hd f l j x w),?_⟩
  funext y
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  let s := (y.2,y.1.1.2.1.1,fun i : ↥(outsiders hd f l j) => y.1.1.2.1.2 i.val)
  let y' := fromOutside t hd f l j s y.1.1.2.2
  let z : Sample (KeyDraw k t X) P R := (y.1.1.2,j.2)
  let z' : Sample (KeyDraw k t X) P R := (y'.1.1.2,j.2)
  have he (x) (hx : j.1 (.inl (j.2 x)) ∈ outsiders hd f l j) :
      actual j.1 z x = actual j.1 z' x := by
    simp only [actual,z,z',y',fromOutside,label,dite_eq_left hx,s]
  exact table_announcement_local j.1 hd f (z := z) (z' := z') rfl rfl rfl
    (multiTable ι j.1 hu v p r) (multiTable_local ι j.1 hu v p r)
    (fun a => he _ (outside_base hd f l j a)) (fun x hx => he _ (outside_row hd f l j x hx))

set_option synthInstance.maxSize 4096

variable [Fintype B] [Fintype Z]
    (model : Announcement n D d (MultiMark B u Z) →
    Kernels n (Vertex d (MultiMark B u Z)) (Arm (MultiMark B u Z)) (Cell (MultiMark B u Z))) (i : Fin n)

def multiPrivate (y : Experiment k t R X P E × X) :
    Selection P E k R × X × FiniteSetup.Probes k t X × X × X × Announcement n D d S ×
      Site n (Vertex d S) (Arm S) :=
  let j : Selection P E k R := (y.1.1.1,y.1.2)
  let c := multiAnnouncement ι hu v p r hd f l y
  (j,y.1.1.2.1.1,y.1.1.2.2,y.2,y.1.1.2.1.2 (keyTargets j.1 f j.2 i),c,
    ((model c).draw (vertices M hd f y.1) (edges M f y.1)).1 i)

theorem multi_private [Fintype P] [Fintype E] [DecidableEq P]
    (hp : v.Marginals p) {δ : ℝ} (ha : v.Accurate δ) (hn : 2 ≤ n) (hf : Placed d f)
    (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k) :
    let a := channel v p t hp hP hk hd f hf l
    marginal (a.law v false) (multiPrivate ι hu v p r hd f l model i) =
      marginal (a.law v true) (multiPrivate ι hu v p r hd f l model i) := by
  intro a
  refine mix_project (fun j => v.actual (selected f j) (outsiders hd f l j) false)
    (fun j => v.actual (selected f j) (outsiders hd f l j) true)
    (fun j => v.extend p t (selected f j) (outsiders hd f l j)) _ ?_
  intro j
  let T := selected f j
  let O := outsiders hd f l j
  let key : T := ⟨keyTargets j.1 f j.2 i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have ht : 2 ≤ T.card := hn.trans_eq (clique_card j.1 f j.2).symm
  apply v.extend_private p t T O hp ha ht (selected_disjoint hd f l j hf) key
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
  have hkey (x) (hx : j.1 (.inl (j.2 x)) ∈ O) : actual j.1 z x = actual j.1 z' x :=
    congrFun (congrArg Prod.snd he) ⟨_,hx⟩
  have hb := fun q => hkey _ (outside_base hd f l j q)
  let m := multiTable ι j.1 hu v p r
  have hlocal := multiTable_local ι j.1 hu v p r
  have hc := table_announcement_local j.1 hd f (z := z) (z' := z') rfl hz hg m hlocal hb
    (fun x hx => hkey _ (outside_row hd f l j x hx))
  refine Prod.ext rfl (Prod.ext hz (Prod.ext hg (Prod.ext hm (Prod.ext hi (Prod.ext hc ?_)))))
  let c := announced (history m hd f l) (vertices m hd f) (fun x => x false) (edges m f) Prod.fst
  change ((model (c z)).draw (vertices m hd f z) (edges m f z)).1 i =
    ((model (c z')).draw (vertices m hd f z') (edges m f z')).1 i
  change c z = c z' at hc
  rw [hc]
  exact table_site_local j.1 hd f (z := z) (z' := z') rfl hz hg m hlocal hb i hi _

end UniversalClique.Native
