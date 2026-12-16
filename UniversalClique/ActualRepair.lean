module

public import UniversalClique.StableSplit

/-!
# Error after applying the stochastic repair to an actual branch

The site predictor is compared after projecting both orientations to
the shorter history. The pair predictor is compared before the long
histories are discarded. For each input, if neither family is flagged,
every positive output keeps the physical pair answers.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset Replica TargetBits FiniteScore FiniteSetup Selective RelativeEntropy MergeUpper
open scoped Classical

private theorem law_change {Z : Type} {out : Fintype Z} {inst : Fintype Z} {p : Z → ℝ}
    (h : @Law Z inst p) : @Law Z out p := by
  cases Subsingleton.elim inst out
  exact h

private theorem recode_version {Ω H M B : Type} [Fintype Ω] [Fintype B] [Nonempty M]
    {p : Ω → ℝ} {x : Ω → B} {l : Ω → M} {w : M → B → ℝ}
    (h : Ω → H) (he : ∀ z y, h z = h y ↔ l z = l y) (hw : Version p x l w) :
    ∃ q, Version p x h q ∧ ∀ z, q (h z) = w (l z) := by
  let f : H → M := fun b => if hb : ∃ z, h z = b then l hb.choose else Classical.arbitrary M
  have hf (z) : f (h z) = l z := by
    have hz : ∃ y, h y = h z := ⟨z,rfl⟩
    rw [show f (h z) = l hz.choose by simp only [f,dite_eq_left hz]]
    exact (he _ _).mp hz.choose_spec
  refine ⟨w ∘ f,⟨?_,fun _ => hw.nn _,fun _ => hw.norm _⟩,fun z => congrArg w (hf z)⟩
  intro z hz
  rw [Function.comp_apply,hf,hw.agrees z hz]
  exact kernel_of_same_views _ _ _ _ (fun z y => (he z y).mpr) (fun z y => (he z y).mp) z

private theorem repair_loss {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (p : Fin m → X → ℝ) (q : Fin m → Y → ℝ) (f : Fin m → X → Y)
    (P : (Fin m → X) → Pairs m → Bool → ℝ) (Q : (Fin m → Y) → Pairs m → Bool → ℝ)
    (τ : ℝ) (a : PairBits m) (x : Fin m → X) (bit : Bool)
    (hq : ∀ i, Law (q i)) (hQ : ∀ y j, Law (Q y j)) :
    (∑ w, repair p q f P Q τ (fun _ _ _ => False) ((fun j => a j.val.1 j.val.2),x) w *
      (if w.1 = fun _ => bit then 0 else 1)) ≤
      (if a = answer bit then 0 else 1) +
        (if ∃ j, τ < tv (P x j) (Q (fun i => f i (x i)) j) then 1 else 0) +
        (if ∃ i, τ < tv (marginal (p i) (f i)) (q i) then 1 else 0) := by
  let K := repair p q f P Q τ (fun _ _ _ => False) ((fun j => a j.val.1 j.val.2),x)
  have hK₀ := (repair_law p q f P Q τ (fun _ _ _ => False) hq hQ ((fun j => a j.val.1 j.val.2),x))
  have hK : Law K := @law_change _ _ _ _ hK₀
  refine le_trans (b := ∑ w, K w * ((if a = answer bit then 0 else 1) +
    (if ∃ j, τ < tv (P x j) (Q (fun i => f i (x i)) j) then 1 else 0) +
    (if ∃ i, τ < tv (marginal (p i) (f i)) (q i) then 1 else 0))) ?_
    (by rw [← sum_mul,hK.norm,one_mul])
  refine sum_le_sum fun w _ => ?_
  change K w * _ ≤ _
  rcases (hK.nn w).eq_or_lt with hz|hz
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hz.le
  by_cases hp : ∃ j, τ < tv (P x j) (Q (fun i => f i (x i)) j)
  · rw [ite_eq_left hp]
    split_ifs <;> norm_num
  by_cases hs : ∃ i, τ < tv (marginal (p i) (f i)) (q i)
  · rw [ite_eq_left hs]
    split_ifs <;> norm_num
  rw [ite_eq_right hp,ite_eq_right hs,add_zero,add_zero]
  push Not at hp hs
  have he := (repair_keeps p q f P Q τ (fun j => a j.val.1 j.val.2) x hs hp w.1 w.2 hz).1
  by_cases ha : a = answer bit
  · have hw : w.1 = fun _ => bit := he.trans (by
      funext j
      simp only [ha,answer,ite_eq_left j.property])
    rw [ite_eq_left hw,ite_eq_left ha]
  rw [ite_eq_right ha]
  split <;> norm_num

variable {n m d k R D t c j u g l h : ℕ} {P E X Y : Type}

abbrev SiteArg (m k t g : ℕ) (Y : Type) :=
  TargetBits.Public (Fin m) g × Replica.Display (Fin k) Y (t+1)

abbrev PairArg (m k t u : ℕ) (Y : Type) :=
  TargetBits.Public (Fin m) u × Replica.Display (Fin k) Y (t+1) ×
    (Fin m → Option (Site (Fin m) u))

variable (f : Slots m D ↪ Slots 1 R) (a : Fin m ↪ Role n d)
  (e : Layout n d R P E) (b : FiniteScore.Sample n d k) (test : PhysicalTests k X)
  (mark : FiniteScore.Sample n d k × X × X → (Fin k → Option X) → Y)

def siteView (g l : ℕ) (i : Fin m) (z : TargetData f k t X P E) :=
  localSite (a.trans b) g i (fineBase (a.trans b) (assignedTest test a) mark g l
    (embedTarget f e b (nativeRows t) z))

def pairView (u g l : ℕ) (i : Pairs m) (z : TargetData f k t X P E) :=
  localPair (a.trans b) u g (endpoints i) ((fun r => twoWay f a e b test u r z),
    fineBase (a.trans b) (assignedTest test a) mark g l (embedTarget f e b (nativeRows t) z))

local notation "panel" => localPanel (t := t) f a e b test mark
local notation "sv" => siteView (t := t) f a e b test mark
local notation "pv" => pairView (t := t) f a e b test mark

theorem site_eq_iff (hg : g ≤ l) (hl : l ≤ t+1) (i : Fin m) (z w : TargetData f k t X P E) :
    panel {i} g z = panel {i} g w ↔ sv g l i z = sv g l i w := by
  simp only [localPanel,map_singleton]
  exact site_fibres _ _ _ i hg hl _ _

theorem pair_eq_iff (hu : u ≤ g) (hg : g ≤ l) (hl : l ≤ t+1) (i : Pairs m)
    (z w : TargetData f k t X P E) :
    panel (endpoints i) u z = panel (endpoints i) u w ↔ pv u g l i z = pv u g l i w :=
  pair_fibres _ _ _ _ (endpoints_card i) hu hg hl _ _

variable [Fintype P] [Fintype E] [Fintype X]
  (v : FiniteSetup k X) (p : X → Fin k → X → ℝ) (hp : v.Marginals p)
  (hP : 2 * (R+1) ≤ Fintype.card P) (hk : Fintype.card P + Fintype.card E ≤ k)
  (he : ∀ q : Selection P E k R, a.trans (restrictSample e q) = keyTargets q.1 f q.2 ∧
    (univ.map a).map (restrictSample e q) = selected f q)

local notation "A" => a.trans b
local notation "dec" => assignedTest test a
local notation "ρ" => v.mixProduct p b (univ.map a) (t+1)
local notation "obs" => fineBase (D := t+1) A dec mark
local notation "L" => embedTarget f e b (nativeRows t)

-- Keep the same decision procedure when rewriting the event under a
-- finite existential quantifier.
private def failure (P : Prop) : ℝ := if P then 1 else 0

private theorem failure_eq (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = failure P := by
  by_cases h : P <;> simp [failure,h]

set_option maxHeartbeats 1200000 in
include he in
/-- The two coarse inputs may come from different displays. For the
pair predictor the readout condition is needed only at the actual short
histories. The repair still uses the specified input at every history. -/
theorem actual_repair_views {τ ε δ : ℝ} (hc : c ≤ u) (hu : u ≤ g)
    (hg : g ≤ l) (ht : l ≤ t+1)
    {S I : Type} (w : Fin m → TargetData f k t X P E → S)
    (q : (Fin m → Site (Fin m) c) → Pairs m → TargetData f k t X P E → I)
    (hw : ∀ i, Reads (sv g l i) (w i))
    (hq : ∀ i, Reads (pv u g l i) (fun z => q (fun r => twoWay f a e b test c r z) i z))
    (hs : DriftBound f v p hp hP hk (twoWay f a e b test c) w (sv g l) τ ε)
    (ha : DriftBound f v p hp hP hk (fun i : Pairs m => targetPairBit f test i.val)
      (fun i z => q (fun r => twoWay f a e b test c r z) i z) (pv u g l) τ ε)
    (F : Fin m → SiteArg m k t g Y → Site (Fin m) u → ℝ)
    (G : Pairs m → PairArg m k t u Y → Bool → ℝ)
    (W : Fin m → S → Site (Fin m) c → ℝ)
    (Q : Pairs m → I → Bool → ℝ)
    (hF : ∀ i, Version ρ (TargetBits.site A dec u i)
      (fun z => localSite A g i (obs g l z)) (F i))
    (hG : ∀ i, Version ρ (pair A dec i.val.1 i.val.2)
      (fun z => localPair A u g (endpoints i)
        ((fun r => TargetBits.site A dec u r z),obs g l z)) (G i))
    (hW : ∀ i, Version (targetProduct f v p t P E) (twoWay f a e b test c i) (w i) (W i))
    (hQ : ∀ i, Version (targetProduct f v p t P E) (targetPairBit f test i.val)
      (fun z => q (fun r => twoWay f a e b test c r z) i z) (Q i))
    {s : ℕ} (hd : s ≤ R) (hf : Placed s f) (depth : ℕ) (bit : Bool)
    (herr : (∑ y, (channel v p t hp hP hk hd f hf depth).law v bit y *
      (if pairBits f (selectDecoder f test) y = answer bit then 0 else 1)) ≤ 2 * δ) :
    let project := fun _ : Fin m => prefixBoth (V := Fin m) hc
    (∑ y, (channel v p t hp hP hk hd f hf depth).law v bit y *
      (let z := targetData f y
       ∑ out, repair (fun i => F i (sv g l i z)) (fun i => W i (w i z)) project
         (fun x i => G i (localPair A u g (endpoints i) (x,obs g l (L z))))
         (fun x i => Q i (q x i z))
         τ (fun _ _ _ => False)
         ((fun i => targetPairBit f test i.val z),(fun i => twoWay f a e b test u i z)) out *
           (if out.1 = fun _ => bit then 0 else 1))) ≤ 2 * δ + 2 * ε := by
  intro project
  have hut := hu.trans (hg.trans ht)
  have h₁ := hs _ (sv g l) W (fun i w => marginal (F i w) (project i))
    hw (fun _ _ _ h => h) hW (fun i => two_way_version f a e b test he v p hP hk hp mark i
      hc hut hu hg (hF i)) hd hf depth bit
  have h₂ := ha _ (pv u g l) Q G hq (fun _ _ _ h => h)
    hQ (fun i => physical_pair_version f a e b test he v p hP hk hp mark i hu hg (hG i))
    hd hf depth bit
  have hsum := add_le_add (add_le_add herr h₂) h₁
  rw [← sum_add_distrib,← sum_add_distrib,add_assoc,← two_mul] at hsum
  refine le_trans (sum_le_sum fun y _ => ?_) hsum
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (channel_nn f v p hp hP hk hd hf depth bit y)
  let z := targetData f y
  have hx (i : Fin m) : project i (twoWay f a e b test u i z) = twoWay f a e b test c i z :=
    prefixBoth_eq A dec hc hut i (L z)
  have hb := repair_loss (fun i => F i (sv g l i z)) (fun i => W i (w i z)) project
    (fun x i => G i (localPair A u g (endpoints i) (x,obs g l (L z))))
    (fun x i => Q i (q x i z)) τ
    (pairBits f (selectDecoder f test) y) (fun i => twoWay f a e b test u i z) bit
    (fun i => ⟨(hW i).nn _,(hW i).norm _⟩) (fun _ i => ⟨(hQ i).nn _,(hQ i).norm _⟩)
  simp only [failure_eq,hx] at hb
  simp only [driftTest,drift,targetPairBit_eq]
  exact hb

private theorem drift_recode {J V H M U B : Type} [Fintype V] [Nonempty M]
    {τ ε : ℝ} {x : J → TargetData f k t X P E → V}
    {coarse : J → TargetData f k t X P E → H} {upper : J → TargetData f k t X P E → U}
    {w : J → TargetData f k t X P E → M} {fine : J → TargetData f k t X P E → B}
    (hs : DriftBound f v p hp hP hk x coarse upper τ ε)
    (heq : ∀ i z y, coarse i z = coarse i y ↔ w i z = w i y)
    (hr : ∀ i, Reads (upper i) (fine i)) :
    DriftBound f v p hp hP hk x w fine τ ε := by
  intro L' l' W Q hl' hu hW hQ s hd hf depth bit
  choose W' hW' eqW using fun i => recode_version (coarse i) (heq i) (hW i)
  have h := hs L' l' W' Q (fun i z y h => (heq i z y).mpr (hl' i z y h))
    (fun i z y h => hu i z y (hr i z y h)) hW' hQ hd hf depth bit
  simp only [driftTest,failure_eq,drift,eqW] at h
  simp only [driftTest,drift]
  exact h

set_option maxHeartbeats 1200000 in
include he in
theorem actual_repair_error {τ ε δ : ℝ} (hc : c ≤ j) (hj : j < u) (hu : u ≤ g)
    (hg : g ≤ l) (hl : l < h) (ht : h ≤ t)
    (hs : DriftBound f v p hp hP hk (twoWay f a e b test c)
      (fun i => panel {i} j) (fun i => panel {i} h) τ ε)
    (ha : DriftBound f v p hp hP hk (fun i : Pairs m => targetPairBit f test i.val)
      (fun i => panel (endpoints i) c) (fun i => panel (endpoints i) h) τ ε)
    (F : Fin m → SiteArg m k t g Y → Site (Fin m) u → ℝ)
    (G : Pairs m → PairArg m k t u Y → Bool → ℝ)
    (W : Fin m → SiteArg m k t j Y → Site (Fin m) c → ℝ)
    (Q : Pairs m → PairArg m k t c Y → Bool → ℝ)
    (hF : ∀ i, Version ρ (TargetBits.site A dec u i)
      (fun z => localSite A g i (obs g l z)) (F i))
    (hG : ∀ i, Version ρ (pair A dec i.val.1 i.val.2)
      (fun z => localPair A u g (endpoints i)
        ((fun r => TargetBits.site A dec u r z),obs g l z)) (G i))
    (hW : ∀ i, Version (targetProduct f v p t P E) (twoWay f a e b test c i) (sv j l i) (W i))
    (hQ : ∀ i, Version (targetProduct f v p t P E) (targetPairBit f test i.val)
      (pv c j l i) (Q i))
    {s : ℕ} (hd : s ≤ R) (hf : Placed s f) (depth : ℕ) (bit : Bool)
    (herr : (∑ y, (channel v p t hp hP hk hd f hf depth).law v bit y *
      (if pairBits f (selectDecoder f test) y = answer bit then 0 else 1)) ≤ 2 * δ) :
    let project := fun _ : Fin m => prefixBoth (V := Fin m) (hc.trans hj.le)
    (∑ y, (channel v p t hp hP hk hd f hf depth).law v bit y *
      (let z := targetData f y
       ∑ w, repair (fun i => F i (sv g l i z)) (fun i => W i (sv j l i z)) project
         (fun x i => G i (localPair A u g (endpoints i) (x,obs g l (L z))))
         (fun x i => Q i (localPair A c j (endpoints i) (x,obs j l (L z))))
         τ (fun _ _ _ => False)
         ((fun i => targetPairBit f test i.val z),(fun i => twoWay f a e b test u i z)) w *
           (if w.1 = fun _ => bit then 0 else 1))) ≤ 2 * δ + 2 * ε := by
  have hlt : l ≤ t+1 := by omega
  have hjg := hj.le.trans hu
  have hjl := hjg.trans hg
  have hmono (S : Finset (Fin m)) {x y : ℕ} (hxy : x ≤ y) : Reads (panel S y) (panel S x) :=
    fun z w hzw => small_mono _ _ hxy _ _ hzw
  have hsi := site_eq_iff f a e b test mark hjl hlt
  have hsf := site_eq_iff f a e b test mark hg hlt
  have hpi := pair_eq_iff f a e b test mark hc hjl hlt
  have hpf := pair_eq_iff f a e b test mark hu hg hlt
  refine actual_repair_views f a e b test mark v p hp hP hk he (hc.trans hj.le)
    hu hg hlt (sv j l) (fun x i z => localPair A c j (endpoints i) (x,obs j l (L z)))
    ?_ ?_ ?_ ?_ F G W Q hF hG hW hQ hd hf depth bit herr
  · exact fun i z w hh => (hsi i z w).mp (hmono _ hjg z w ((hsf i z w).mpr hh))
  · exact fun i z w hh => (hpi i z w).mp
      (hmono _ (hc.trans hj.le) z w ((hpf i z w).mpr hh))
  · exact drift_recode f v p hp hP hk hs hsi
      (fun i z w hh => (hsf i z w).mp (hmono _ (hg.trans hl.le) z w hh))
  · exact drift_recode f v p hp hP hk ha hpi
      (fun i z w hh => (hpf i z w).mp (hmono _ (hu.trans (hg.trans hl.le)) z w hh))

end UniversalClique.Native
