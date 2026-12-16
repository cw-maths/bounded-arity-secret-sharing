module

public import UniversalClique.TableRead

/-!
# Reading whole native blocks from a replica display

The slot witnesses identify ordinary roles independently of the two
random injections. A true flag permits the corresponding zero key.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native.Table

open Finset FiniteScore FiniteSetup
open scoped Classical

variable {n d k u t R : ℕ} {P E B X Z Y : Type}

def SlotAt (k : ℕ) (e : Layout n d R P E) (U : Finset (Fin n)) (T : Finset (Role n d))
    (i : Grid.Slots 1 R) (f : Bool) : Prop :=
  ∃ x ∈ U, (f = true → Sum.inl x ∈ T) ∧
    ∀ q : Selection P E k R, restrictSample e q (.inl x) = q.1 (.inl (q.2 i))

theorem SlotAt.weaken {e : Layout n d R P E} {U : Finset (Fin n)} {T : Finset (Role n d)}
    {i : Grid.Slots 1 R} {f : Bool} (h : SlotAt k e U T i f)
    (g : Bool) (hg : g = true → f = true) : SlotAt k e U T i g := by
  obtain ⟨x,hx,hf,hq⟩ := h
  exact ⟨x,hx,hf ∘ hg,hq⟩

def panel (e : Layout n d R P E) (b : FiniteScore.Sample n d k)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y) (T : Finset (Role n d))
    (l : ℕ) (w : Experiment k t R X P E × X) :=
  Replica.block (Replica.read (fun _ => mark)) (T.map b) l
    (embedChannel e b (ordinaryOrder t) w)

private theorem enabled (f : Bool) (i : Choice u) (hi : allowed f i = some none) :
    f = true := by
  rcases i with _|(_|j) <;> cases f <;> simp_all [allowed]

variable [Fintype X] (σ : B ↪ Fin d × Fin n) (ι : B ↪ E) (hu : u ≤ t)
    (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (U : Finset (Fin n))
    (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (r : ℝ → Z)
    (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)
    (hm : ∀ w a w' a', mark w a = mark w' a' →
      v.mixMark p b U r w a = v.mixMark p b U r w' a')
    (hz : ∀ (q : Selection P E k R) c,
      restrictSample e q (.inr (σ c)) = q.1 (.inr (ι c)))
    {T : Finset (Role n d)} {l : ℕ} (hl : u < l)
    {w w' : Experiment k t R X P E × X}
    (he : panel e b mark T l w = panel e b mark T l w')

local notation "M" => multiMarks ι hu v p r P

include hm hz hl he

set_option maxHeartbeats 500000 in
theorem mark_eq {i j : Grid.Slots 1 R} {f g : Bool}
    (hi : SlotAt k e U T i f) (hj : SlotAt k e U T j g) :
    M w.1.1 (w.1.2 i) (w.1.2 j) f g = M w'.1.1 (w'.1.2 i) (w'.1.2 j) f g := by
  obtain ⟨x,hx,hf,h₁⟩ := hi
  obtain ⟨y,hy,hg,h₂⟩ := hj
  funext γ A a c
  let c' := if x = y then (none : Choice u) else allowed g c
  let ad := addr σ x y A (allowed f a) c' b hu γ
  have hold : Replica.Old l ad := addr_old _ _ _ _ _ _ _ _ _ hl
  have hzero : Replica.zeros ad ⊆ T.map b := by
    refine addr_zeros _ _ _ _ _ _ _ _ _ (fun h => ite_eq_left h)
      (fun h => hf (enabled _ _ h)) ?_
    intro h
    split at h
    · cases h
    exact hg (enabled _ _ h)
  have hval (z : Experiment k t R X P E × X) :
      Replica.read (fun _ => v.mixMark p b U r) false ad
        (embedChannel e b (ordinaryOrder t) z) =
          some (M z.1.1 (z.1.2 i) (z.1.2 j) f g γ A a c) := by
    let q : Selection P E k R := (z.1.1.1,z.1.2)
    exact read_entry σ ι hu e b q z.1.1.2 z.2 γ x y (q.2 i) (q.2 j)
      (h₁ q) (h₂ q) (hz q) v p r hx hy f g A a c
  apply Option.some.inj
  rw [← hval w,← hval w']
  exact hm _ _ _ _ ((Replica.display_eq _).mp he false ad ⟨hold,hzero⟩)

theorem agree {i j : Grid.Slots 1 R} {f g : Bool}
    (hi : SlotAt k e U T i f) (hj : SlotAt k e U T j g) :
    Agree M w.1 w'.1 i j f g := by
  funext a c
  have ha := hi.weaken (a && f) fun h => (Bool.and_eq_true _ _ |>.mp h).2
  have hc := hj.weaken (c && g) fun h => (Bool.and_eq_true _ _ |>.mp h).2
  exact Prod.ext (mark_eq σ ι hu e b U v p r mark hm hz hl he ha hc)
    (mark_eq σ ι hu e b U v p r mark hm hz hl he hc ha)

end UniversalClique.Native.Table
