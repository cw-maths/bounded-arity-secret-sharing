module

public import UniversalClique.FiniteSetup
public import UniversalClique.CoreCode
public import UniversalClique.EntropyCore
public import UniversalClique.CoreInformation
public import UniversalClique.GoodEvent

/-!
# Reducing the countable setup to one finite record

Choose one finite set of original outcomes that captures nearly all
mass and entropy. Compress each observation independently by identifying
only values absent from this set. All targets keep their privacy tests.
On the image of the chosen support points, every pair decoder works.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Compression

open BoundedArity Finset
open scoped Classical

variable {Ω X Y R : Type} {k : ℕ}

theorem code_matches (F : Finset Ω) (f : Ω → X) : Matches F f (code F f) :=
  ⟨fun _ _ => code_eq F f,fun _ hw => code_reflect F f hw⟩

theorem private_map (μ : PMF Ω) (r : Ω → R) (s : R → Bool) (f : R → X)
    (h : Private μ (s ∘ r) (f ∘ r)) : Private (μ.map r) s f := by
  intro test
  rw [PMF.map_comp]
  exact h test

/-- A deterministic decoder on the compressed view. This argument
only uses fidelity on core fibres, with no condition outside the core. -/
theorem code_decoder (μ : PMF Ω) (s : Ω → Bool) (F : Finset Ω)
    {f : Ω → X} {g : Ω → Y} (hm : Matches F f g) (h : Recovers μ s f) :
    ∃ d : Y → Bool, ∀ w ∈ F, w ∈ μ.support → d (g w) = s w := by
  obtain ⟨d,hd⟩ := h
  refine ⟨fun y => if hy : ∃ v, g v = y then d (f hy.choose) else false,?_⟩
  intro w hw hs
  have e : ∃ v, g v = g w := ⟨w,rfl⟩
  dsimp only
  rw [dite_eq_left e, hm.2 w hw _ e.choose_spec, hd w hs]

theorem cmi_map {Z : Type} (μ : PMF Ω) (r : Ω → R) (x : R → X) (y : R → Y) (z : R → Z) :
    cmi (μ.map r) x y z = cmi μ (x ∘ r) (y ∘ r) (z ∘ r) := by
  unfold cmi
  simp only [PMF.map_comp]
  rfl

variable (u : Setup k) (F : Finset u.Ω)

/-- The only uncompressed coordinate is the secret itself. -/
def encode (w : u.Ω) : RecordSpace k (Option F) :=
  (u.secret w,code F u.z w,fun i => code F (u.share i) w,fun T => code F (u.msg T) w)

def compress : FiniteSetup k (Option F) where
  law := u.μ.map (encode u F)
  fair := fun b => by rw [PMF.map_comp]; exact u.fair b

theorem key_matches (A : Finset (Fin k)) : Matches F (u.givenKeys A) (keys u F A) :=
  ⟨fun _ _ => keys_eq u F A,fun _ hw => keys_reflect u F A hw⟩

theorem accurate (h : u.Implements) {ε : ℝ} (hF : (∑ w ∈ F, (u.μ w).toReal) ≥ 1 - ε) :
    (compress u F).Accurate ε := by
  obtain ⟨good,hgood,hwit⟩ := good_event u.μ F (encode u F) ε hF
  refine ⟨private_map u.μ (encode u F) Prod.fst ((compress u F).setup.givenKeys univ)
    ((key_matches u F univ).private h.1),good,hgood,?_⟩
  intro T ht
  obtain ⟨hd,hp⟩ := h.2 T ht
  constructor
  · intro i hi j hj hne
    have hm := (code_matches F u.z).pair ((code_matches F (u.msg T)).pair
      ((code_matches F (u.share i)).pair (code_matches F (u.share j))))
    obtain ⟨d,hdec⟩ := code_decoder u.μ u.secret F hm (hd i hi j hj hne)
    refine ⟨d,fun z hz => ?_⟩
    obtain ⟨w,hw,hs,rfl⟩ := hwit z hz
    exact hdec w hw hs
  intro i hi
  apply private_map u.μ (encode u F)
  exact ((key_matches u F (insert i Tᶜ)).pair (code_matches F (u.msg T))).private (hp i hi)

theorem within {C ε : ℝ} (h : u.Within C)
    (he : ∀ (A B : Type) (f : u.Ω → A) (g : u.Ω → B),
      Matches F f g → pmfEntropyReal (u.μ.map f) ≤ pmfEntropyReal (u.μ.map g) + ε) :
    (compress u F).setup.Within (C + 2*ε) := by
  constructor
  · intro i j hij A hi hj
    have hm := cmi_le u.μ u.entropyFinite F ε he (code_matches F (u.share i))
      (code_matches F (u.share j)) (key_matches u F A)
    change cmi (u.μ.map (encode u F)) (fun z => z.2.2.1 i) (fun z => z.2.2.1 j)
      (fun z => (z.2.1,fun i : A => z.2.2.1 i.val)) ≤ _
    rw [cmi_map]
    exact hm.trans (add_le_add (h.1 i j hij A hi hj) le_rfl)
  intro T ht i A hi
  have hm := cmi_le u.μ u.entropyFinite F ε he (code_matches F (u.share i))
    (code_matches F (u.msg T)) (key_matches u F A)
  change cmi (u.μ.map (encode u F)) (fun z => z.2.2.1 i) (fun z => z.2.2.2 T)
    (fun z => (z.2.1,fun i : A => z.2.2.1 i.val)) ≤ _
  rw [cmi_map]
  exact hm.trans (add_le_add (h.2 T ht i A hi) le_rfl)

/-- A single finite law retains exact privacy, has simultaneous decoding
error at most ε and increases each conditional price by at most 2ε bits. -/
theorem finite_setup {C ε : ℝ} (hi : u.Implements) (hw : u.Within C) (hε : 0 < ε) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (v : FiniteSetup k X),
      v.Accurate ε ∧ v.setup.Within (C + 2*ε) := by
  obtain ⟨F,hF,he⟩ := core u.μ u.entropyFinite ε hε
  exact ⟨Option F,inferInstance,inferInstance,compress u F,accurate u F hi hF,
    within u F hw fun A B f g hm => he A B f g hm.2 hm.1⟩

end UniversalClique.Compression
