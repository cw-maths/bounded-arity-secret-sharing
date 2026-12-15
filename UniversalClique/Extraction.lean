module

public import UniversalClique.Activation
public import UniversalClique.Setup

/-!
# Exact privacy and reconstruction from one physical deal

Fix the public choices. The public view is exactly a coalition of physical
shares. The local keys are individual data shares. Each message is a pair of
helper shares. All of these variables use the same draw as the original
scheme. No information price is claimed for this deterministic choice.
-/

@[expose] public section

namespace UniversalClique

open BoundedArity Finset
open scoped ENNReal

variable {Ω V W : Type} {μ : PMF Ω} {secret : Ω → Bool} {v : Ω → V} {w : Ω → W}

/-- Privacy passes to any observation determined by a private view. -/
theorem Private.of_factors (hv : Private μ secret v) (hw : w.FactorsThrough v) :
    Private μ secret w := by
  intro test
  have ht : (test ∘ w).FactorsThrough v := fun _ _ e => congrArg test (hw e)
  let t := Function.extend v (test ∘ w) (fun _ => false)
  have he : (fun a => (secret a, test (w a))) = fun a => (secret a, t (v a)) := by
    funext a
    exact congrArg (Prod.mk (secret a)) (ht.extend_apply (fun _ => false) a).symm
  rw [he]
  exact hv t

/-- Reconstruction passes to any observation determining a recovering view. -/
theorem Recovers.of_factors (hv : Recovers μ secret v) (hw : v.FactorsThrough w) :
    Recovers μ secret w := by
  obtain ⟨test, ht⟩ := hv
  have hf : (test ∘ v).FactorsThrough w := fun _ _ e => congrArg test (hw e)
  exact ⟨Function.extend w (test ∘ v) (fun _ => false),
    fun a ha => (hf.extend_apply (fun _ => false) a).trans (ht a ha)⟩

variable {P : Type} {n k : ℕ}

theorem Deal.view_eq_iff (d : Deal P) {A : Finset P} {a b : d.Ω} :
    d.view A a = d.view A b ↔ ∀ p ∈ A, d.share p a = d.share p b :=
  ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p.val p.property⟩

/-- B is the base coalition, Y picks the individual key holders,
and X, X' select the two helpers for each target. -/
def readSetup (d : Deal P) (hfin : pmfEntropy d.μ ≠ ⊤) (B : Finset P)
    (Y : Fin n → P) (X X' : Finset (Fin n) → P) : Setup n where
  Ω := d.Ω
  countableΩ := d.countableΩ
  μ := d.μ
  secret := d.secret
  fair := d.fair
  Alphabet i := d.Alphabet (Y i)
  countableAlphabet i := d.countableAlphabet _
  share i := d.share (Y i)
  entropyFinite := hfin
  Public := ∀ p : B, d.Alphabet p.val
  countablePublic := by
    let (p : B) : Countable (d.Alphabet p.val) := d.countableAlphabet _
    infer_instance
  z := d.view B
  Message T := d.Alphabet (X T) × d.Alphabet (X' T)
  countableMessage T := by
    let := d.countableAlphabet (X T)
    let := d.countableAlphabet (X' T)
    infer_instance
  msg T a := (d.share (X T) a, d.share (X' T) a)

theorem readSetup_implements [DecidableEq P] (d : Deal P) (hfin : pmfEntropy d.μ ≠ ⊤)
    {auth : Finset P → Prop} (hd : d.Perfect auth)
    (B : Finset P) (Y : Fin n → P) (X X' : Finset (Fin n) → P)
    (hbase : ¬auth (B ∪ univ.image Y))
    (hgate : ∀ T A : Finset (Fin n), auth (insert (X T) (insert (X' T) (B ∪ A.image Y))) ↔
      ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∈ A ∧ q ∈ A) :
    (readSetup d hfin B Y X X').Implements := by
  constructor
  · apply (hd.2 _ hbase).of_factors
    intro a b h
    have he := d.view_eq_iff.mp h
    refine Prod.ext (d.view_eq_iff.mpr (fun p hp => he p (mem_union_left _ hp))) ?_
    funext p
    exact he (Y p.val) (mem_union_right _ (mem_image_of_mem Y p.property))
  intro T _
  constructor
  · intro i hi j hj hij
    have ha := (hgate T {i, j}).mpr ⟨i, hi, j, hj, hij, by simp, by simp⟩
    apply (hd.1 _ ha).of_factors
    intro a b h
    change (d.view B a, (d.share (X T) a, d.share (X' T) a), d.share (Y i) a,
      d.share (Y j) a) = (d.view B b, (d.share (X T) b, d.share (X' T) b), d.share (Y i) b,
      d.share (Y j) b) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hb, ⟨hx, hx'⟩, hi', hj'⟩ := h
    apply d.view_eq_iff.mpr
    intro p hp
    simp only [mem_insert, mem_union, mem_image, mem_singleton] at hp
    rcases hp with rfl | rfl | hp | ⟨q, hq, rfl⟩
    · exact hx
    · exact hx'
    · exact d.view_eq_iff.mp hb _ hp
    · rcases hq with rfl | rfl
      · exact hi'
      · exact hj'
  · intro i hi
    have ha : ¬auth (insert (X T) (insert (X' T) (B ∪ (insert i Tᶜ).image Y))) := by
      rw [hgate]
      rintro ⟨p, hp, q, hq, hne, hp', hq'⟩
      have hpi : p = i := (mem_insert.mp hp').resolve_right (fun h => mem_compl.mp h hp)
      have hqi : q = i := (mem_insert.mp hq').resolve_right (fun h => mem_compl.mp h hq)
      exact hne (hpi.trans hqi.symm)
    apply (hd.2 _ ha).of_factors
    intro a b h
    have he := d.view_eq_iff.mp h
    refine Prod.ext (Prod.ext (d.view_eq_iff.mpr (fun p hp => he p (by simp [hp]))) ?_)
      (Prod.ext (he _ (mem_insert_self _ _)) (he _ (by simp)))
    funext p
    exact he (Y p.val) (by
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_union_right _ (mem_image_of_mem Y p.property))


/-- Adding data keys leaves the selected guards, stage, and helpers unchanged. -/
theorem slice_union_keys (s : Row k → Offset k) (i : Stage k) (j : Offset k)
    (H : Finset (Helper k)) (D : Finset (DataSite k)) (e : Fin n ↪ Row k)
    (A : Finset (Fin n)) :
    slice s i H D ∪ A.image (fun p => site s j (e p)) =
      slice s i H (D ∪ A.image (fun p => (e p, column (s (e p)) j))) := by
  ext x
  rcases x with d | g | a | b <;> simp [slice, site, data]

theorem clique_pullback (e : Fin n ↪ Row k) (T A : Finset (Fin n)) (P : Row k → Prop)
    (he : ∀ p, P (e p) ↔ p ∈ A) :
    clique (T.map e) P ↔ ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∈ A ∧ q ∈ A := by
  constructor
  · rintro ⟨x, hx, y, hy, hn, h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hy
    exact ⟨p, hp, q, hq, fun h => hn (congrArg e h), (he p).mp h1, (he q).mp h2⟩
  · rintro ⟨p, hp, q, hq, hn, h1, h2⟩
    exact ⟨e p, mem_map_of_mem e hp, e q, mem_map_of_mem e hq,
      fun h => hn (e.injective h), (he p).mpr h1, (he q).mpr h2⟩

/-- The same physical scheme supplies a public view and one two-share message
for every clique. The public data D can include arbitrary data positions other
than the selected keys, such as all earlier groups and any disjoint prefix.
This theorem makes no claim about the two conditional information prices. -/
theorem extract_fixed_setup (code : Codec k) (hk : 2 ≤ k) (d : Deal (Participant k))
    (hfin : pmfEntropy d.μ ≠ ⊤) (hd : d.Perfect (authorized code))
    (s : Row k → Offset k) (i : Stage k) (j : Offset k) (e : Fin n ↪ Row k)
    (D : Finset (DataSite k)) (hD : ∀ p, (e p, column (s (e p)) j) ∉ D) :
    ∃ (H : Finset (Helper k)) (x y : Finset (Fin n) → Helper k),
      H.card + 1 = threshold i ∧ (∀ T, x T ∉ H ∧ y T ∉ H) ∧
      (readSetup d hfin (slice s i H D) (fun p => site s j (e p))
        (fun T => helper false (x T)) (fun T => helper true (y T))).Implements := by
  obtain ⟨H, hsize, hbase, hgate⟩ := two_helper_activation code hk i
  have hw (T : Finset (Fin n)) := hgate j (T.map e)
  choose x y hxy using hw
  refine ⟨H, x, y, hsize, fun T => ⟨(hxy T).1, (hxy T).2.1⟩, ?_⟩
  apply readSetup_implements d hfin hd
  · rw [slice_union_keys]
    exact hbase _ _
  · intro T A
    rw [slice_union_keys]
    exact ((hxy T).2.2 s _).trans (clique_pullback e T A _ (by
      intro p
      simp only [mem_union, mem_image, Prod.mk.injEq, hD, false_or]
      constructor
      · rintro ⟨q, hq, he, _⟩
        exact e.injective he ▸ hq
      · intro hp
        exact ⟨p, hp, rfl, rfl⟩))

end UniversalClique
