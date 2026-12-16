module

public import UniversalClique.NativeDecoderProbesLaw

/-!
# One physical decoder table at all copy choices

Use the same function of the target set, physical pair, public value,
message and two keys for every choice of real and positive copies.
The public and the one-site lists may use different probe depths.
The unused half of each pair table, including its diagonal, is constant.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid Finset RelativeEntropy FiniteScore
open scoped Classical

abbrev PhysicalTests (k : ℕ) (X : Type) :=
  Finset (Fin k) → Fin k → Fin k → X × X × X × X → Bool

abbrev DecoderFamily (n k R : ℕ) (P E X : Type) :=
  Fin n → Fin n → Selection P E k R → X × X × X × X → Bool

abbrev PublicBits (n b : ℕ) := Fin n → Fin n → Fin b → Fin b → Bool
abbrev SiteBits (n c : ℕ) := Fin n → Fin c → Bool
abbrev PairBits (n : ℕ) := Fin n → Fin n → Bool

variable {k n d D R t b c : ℕ} {P E X : Type}
  (f : Slots n D ↪ Slots 1 R) (g : DecoderFamily n k R P E X)

def selectDecoder (a : PhysicalTests k X) : DecoderFamily n k R P E X :=
  fun i j q => a (selected f q) (selectedKey f q i).val (selectedKey f q j).val

def positivePair (h : Fin b → Fin t) (q : Selection P E k R) (x m : X)
    (w : FiniteSetup.Probes k t X) : PublicBits n b :=
  fun i j u v => if i < j then
    g i j q (x,m,w (h u).succ (selectedKey f q i).val,w (h v).succ (selectedKey f q j).val)
    else false

def mixedPair (h : Fin c → Fin t) (i : Fin n) (q : Selection P E k R) (x m : X)
    (w : FiniteSetup.Probes k t X) (key : X) : SiteBits n c :=
  fun j u =>
    let other := w (h u).succ (selectedKey f q j).val
    if i < j then g i j q (x,m,key,other) else if j < i then g j i q (x,m,other,key)
      else false

def publicBits (h : Fin b → Fin t) (y : Experiment k t R X P E × X) : PublicBits n b :=
  positivePair f g h (y.1.1.1,y.1.2) y.1.1.2.1.1 y.2 y.1.1.2.2

def siteBits (h : Fin c → Fin t) (i : Fin n) (y : Experiment k t R X P E × X) : SiteBits n c :=
  let q : Selection P E k R := (y.1.1.1,y.1.2)
  mixedPair f g h i q y.1.1.2.1.1 y.2 y.1.1.2.2 (y.1.1.2.1.2 (selectedKey f q i).val)

def pairBits (y : Experiment k t R X P E × X) : PairBits n :=
  fun i j => if i < j then rawTest f i j (g i j) y else false

def answer (s : Bool) : PairBits n := fun i j => if i < j then s else false

def pairAnswers (q : Selection P E k R) {B : Finset (Fin k)}
    (a : FiniteSetup.Triple (selected f q) B X) : PairBits n :=
  fun i j => if i < j then
    FiniteSetup.pairTest (selectedKey f q i) (selectedKey f q j) (g i j q) a
    else false

theorem pairAnswers_eq (q : Selection P E k R) (B : Finset (Fin k))
    (y : KeyDraw k t X × X) :
    pairAnswers f g q (FiniteSetup.recoverTriple (selected f q) B y) =
      pairBits f g (label q y) := rfl

variable [Fintype X] (v : FiniteSetup k X) {δ : ℝ}

theorem physical_tests (ha : v.Accurate δ) :
    ∃ (a : PhysicalTests k X) (good : RecordSpace k X → Bool), (v.law.map good false).toReal ≤ δ ∧
      ∀ T : Finset (Fin k), 2 ≤ T.card → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ z, good z = true →
        a T i j (z.2.1,z.2.2.2 T,z.2.2.1 i,z.2.2.1 j) = z.1 := by
  obtain ⟨_,good,hgood,h⟩ := ha
  have get (T : Finset (Fin k)) (i j : Fin k) :
      ∃ d : X × X × X × X → Bool, 2 ≤ T.card → i ∈ T → j ∈ T → i ≠ j → ∀ z, good z = true →
        d (z.2.1,z.2.2.2 T,z.2.2.1 i,z.2.2.1 j) = z.1 := by
    by_cases e : 2 ≤ T.card ∧ i ∈ T ∧ j ∈ T ∧ i ≠ j
    · obtain ⟨d,hd⟩ := (h T e.1).1 i e.2.1 j e.2.2.1 e.2.2.2
      exact ⟨d,fun _ _ _ _ => hd⟩
    exact ⟨fun _ => false,fun ht hi hj hn => (e ⟨ht,hi,hj,hn⟩).elim⟩
  choose a ha using get
  exact ⟨a,good,hgood,fun T hT i hi j hj => ha T i j hT hi hj⟩

private theorem bad_pair_bound (q : Selection P E k R) (B : Finset (Fin k))
    (s : Bool) (good : RecordSpace k X → Bool) (hgood : (v.law.map good false).toReal ≤ δ)
    (h : ∀ z, good z = true →
      pairAnswers f g q (FiniteSetup.targets (selected f q) z,FiniteSetup.message (selected f q) z,
        FiniteSetup.outside B z) = answer z.1) :
    (∑ a, v.actual (selected f q) B s a *
      (if pairAnswers f g q a = answer s then 0 else 1)) ≤ 2 * δ := by
  let T := selected f q
  let err := fun a : FiniteSetup.Triple T B X => decide (pairAnswers f g q a ≠ answer s)
  have he : (∑ a, v.actual T B s a * (if pairAnswers f g q a = answer s then 0 else 1)) =
      marginal (v.actual T B s) err true := by
    refine sum_congr rfl fun a _ => ?_
    by_cases ht : pairAnswers f g q a = answer s <;> simp [ht,err]
  rw [he,FiniteSetup.actual,FiniteSetup.withBit,branch_mass]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hgood) (by norm_num)
  change _ ≤ weights (v.law.map good) false
  rw [← weights_map,← weights_map]
  refine sum_le_sum fun z _ => ?_
  by_cases hg : good z = true
  · by_cases hs : z.1 = s <;> simp [err,T,h z hg,hg,hs]
  have hz : good z = false := by simpa using hg
  rw [hz,ite_eq_left (rfl : false = false)]
  split
  · exact le_rfl
  exact weights_nn _ _

/-- Swapping the two keys and their supplied values leaves the answer
unchanged. This also applies to probes outside the support of the setup. -/
def SymmetricTests (a : PhysicalTests k X) : Prop :=
  ∀ T i j x m u w, a T i j (x,m,u,w) = a T j i (x,m,w,u)

/-- Choose an order by physical key index before evaluating any probes.
The same good event works simultaneously for both orientations. -/
theorem symmetric_channel_pair_bits (ha : v.Accurate δ) :
    ∃ a : PhysicalTests k X, SymmetricTests a ∧ ∀ {n d D R t : ℕ} {P E : Type}
      [Fintype P] [DecidableEq P] [Fintype E] (p : X → Fin k → X → ℝ)
      (hp : v.Marginals p) (hP : 2 * (R+1) ≤ Fintype.card P)
      (hk : Fintype.card P + Fintype.card E ≤ k) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R)
      (hf : Placed d f) (l : ℕ), 2 ≤ n → ∀ s,
        let c := channel v p t hp hP hk hd f hf l
        (∑ y, c.law v s y * (if pairBits f (selectDecoder f a) y = answer s then 0 else 1))
          ≤ 2 * δ := by
  obtain ⟨d₀,good,hgood,hdec⟩ := physical_tests v ha
  let a : PhysicalTests k X := fun T i j z =>
    if i < j then d₀ T i j z else if j < i then d₀ T j i (z.1,z.2.1,z.2.2.2,z.2.2.1)
    else false
  have H (T : Finset (Fin k)) (ht : 2 ≤ T.card) (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hn : i ≠ j)
      (z : RecordSpace k X) (hz : good z = true) :
      a T i j (z.2.1,z.2.2.2 T,z.2.2.1 i,z.2.2.1 j) = z.1 := by
    rcases hn.lt_or_gt with h|h
    · simp only [a,ite_eq_left h]
      exact hdec T ht i hi j hj hn z hz
    simp only [a,ite_eq_right h.not_gt,ite_eq_left h]
    exact hdec T ht j hj i hi hn.symm z hz
  refine ⟨a,?_,?_⟩
  · intro T i j x m u w
    rcases lt_trichotomy i j with h|rfl|h
    · simp only [a,ite_eq_left h,ite_eq_right h.not_gt]
    · simp [a]
    simp only [a,ite_eq_left h,ite_eq_right h.not_gt]
  intro n d D R t P E _ _ _ p hp hP hk hd f hf l hn s c
  let g : DecoderFamily n k R P E X := selectDecoder f a
  let F := fun (q : Selection P E k R) (w : Inputs hd f l X q) (_ : FiniteSetup.Probes k t X) =>
    if pairAnswers f g q w = answer s then (0 : ℝ) else 1
  refine (channel_actual_test hd f l v p t hp hP hk hf ha s F).trans_le ?_
  refine le_trans (b := ∑ q, c.w q * (2 * δ)) ?_ (by rw [← sum_mul,c.norm,one_mul])
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (c.nn q)
  have hm (x : X) : ∑ w : FiniteSetup.Probes k t X, FiniteSetup.probeMass p x w = 1 :=
    ArmProduct.prod_sum (p := fun a (_ : Fin (t+1)) (r : Fin k → X) => ∏ i, p a i (r i))
      (fun a _ => ArmProduct.prod_sum hp.norm a) x
  simp only [F,← sum_mul,hm,one_mul]
  refine bad_pair_bound f g v q _ s good hgood ?_
  intro z hz
  have ht : 2 ≤ (selected f q).card := hn.trans_eq (clique_card q.1 f q.2).symm
  funext i j
  by_cases he : i < j
  · rw [pairAnswers,answer,ite_eq_left he,ite_eq_left he]
    exact H _ ht _ (selectedKey f q i).property _ (selectedKey f q j).property
      (fun e => he.ne ((keyTargets q.1 f q.2).injective e)) z hz
  simp [pairAnswers,answer,he]

/-- A single choice of physical tests works for all samplings. The
error bound is for the entire pair table at once in each branch. -/
theorem channel_pair_bits (ha : v.Accurate δ) :
    ∃ a : PhysicalTests k X, ∀ {n d D R t : ℕ} {P E : Type}
      [Fintype P] [DecidableEq P] [Fintype E] (p : X → Fin k → X → ℝ)
      (hp : v.Marginals p) (hP : 2 * (R+1) ≤ Fintype.card P)
      (hk : Fintype.card P + Fintype.card E ≤ k) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R)
      (hf : Placed d f) (l : ℕ), 2 ≤ n → ∀ s,
        let c := channel v p t hp hP hk hd f hf l
        (∑ y, c.law v s y * (if pairBits f (selectDecoder f a) y = answer s then 0 else 1))
          ≤ 2 * δ := by
  obtain ⟨a,_,h⟩ := symmetric_channel_pair_bits v ha
  exact ⟨a,h⟩

end UniversalClique.Native
