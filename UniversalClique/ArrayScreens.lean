module

public import UniversalClique.ArrayFillings
public import UniversalClique.ArrayReading
public import UniversalClique.TaggedPair

/-!
# Screening private labels for an array decoder

A function of the other increment and the shared label has a conditional
mean depending only on the local vertex and shared arm. Expanding the
failure event in these tests shows that it is safe to average out the
private labels at either endpoint.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.ArrayModel.Kernels

open RelativeEntropy HistoryChain PartitionSampling PartitionSampling.Template
open Finset

variable {m R : ℕ} {V A L X : Type} [Fintype V] [Fintype A] [Fintype L] [Fintype X]
    (b : Kernels m V A L) (S : Finset (Fin m))
    (i k : Fin m) (hi : i ∉ S) (hk : k ∉ S) (hne : i ≠ k)
    (a : History m V A L)

include hi hk hne

private theorem tagged_aux {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (u w : Ω → Increment m V A L) (label : Ω → L)
    (hf : ∀ (f g : Increment m V A L → ℝ) (t : L → ℝ),
      (∑ z, p z * (f (u z) * g (w z) * t (label z))) =
        ∑ z, b.exposed S i k a z *
          (b.side S i k z.1 a z.2 f * b.side S k i z.1 a z.2 g * t z.2.2.2)) :
    TaggedPair.Side p u w label (fun x => (x.1.1, x.1.2 k)) := by
  intro g t
  have h := mean_of_side p u (fun z => g (w z) * t (label z)) (b.exposed S i k a)
    (fun z => (z.1 i, if i < k then z.2.1 else z.2.2.1))
    (fun x => (x.1.1, x.1.2 k))
    (fun f z => b.side S i k z.1 a z.2 f)
    (fun z => b.side S k i z.1 a z.2 g * t z.2.2.2)
    (b.exposed_nn S i k a)
    (fun f => by simpa only [mul_assoc] using hf f g t)
    (fun f => by
      have h := hf f (fun _ => 1) (fun _ => 1)
      simp only [mul_one] at h
      refine h.trans (sum_congr rfl fun z _ => ?_)
      by_cases hz : b.exposed S i k a z = 0
      · rw [hz,zero_mul,zero_mul]
      rw [b.side_one S k i _ a _ (b.exposed_ne S i k a z hz), mul_one])
    (fun f z M _ => b.side_mul S i k hne z.1 a z.2 f M)
    (fun f z d hz hd he => by
      obtain ⟨M,hM⟩ := b.side_locality S i k hi hk hne a f
      rw [hM _ (b.exposed_ne S i k a z hz), hM _ (b.exposed_ne S i k a d hd), he])
  simpa only [mul_assoc] using h

theorem tagged_left :
    TaggedPair.Side ((records m V A L).two b.law S i k a) Prod.fst (fun z => z.2.1)
      (fun z => z.2.2) (fun w => (w.1.1, w.1.2 k)) :=
  b.tagged_aux S i k hi hk hne a ((records m V A L).two b.law S i k a) _ _ (fun z => z.2.2) (b.factor_given S i k hi hk hne a)

theorem tagged_right :
    TaggedPair.Side ((records m V A L).two b.law S i k a) (fun z => z.2.1) Prod.fst
      (fun z => z.2.2) (fun w => (w.1.1, w.1.2 i)) := by
  refine b.tagged_aux S k i hk hi hne.symm a ((records m V A L).two b.law S i k a) _ _ (fun z => z.2.2) ?_
  intro f g t
  have ex : b.exposed S k i a = b.exposed S i k a := by
    funext z
    unfold exposed
    rw [min_comm k i, max_comm k i]
  rw [ex]
  simpa only [mul_comm] using b.factor_given S i k hi hk hne a g f t

variable (B : Finset (Increment m V A L × Increment m V A L × L))
    (o : Increment m V A L → X) (va : X → V × A)

theorem screens_left (hva : ∀ x, va (o x) = (x.1.1, x.1.2 k))
    (event : X → Increment m V A L → L → Prop)
    (hB : ∀ z, z ∈ B ↔ event (o z.1) z.2.1 z.2.2) :
    Screens ((records m V A L).two b.law S i k a) B Prod.fst (fun z => z.2.1) o := by
  refine screens_of_label _ _ _ _ (fun z => z.2.2) o va event hB ?_
  simp only [hva]
  exact b.tagged_left S i k hi hk hne a

theorem screens_right (hva : ∀ x, va (o x) = (x.1.1, x.1.2 i))
    (event : X → Increment m V A L → L → Prop)
    (hB : ∀ z, z ∈ B ↔ event (o z.2.1) z.1 z.2.2) :
    Screens ((records m V A L).two b.law S i k a) B (fun z => z.2.1) Prod.fst o := by
  refine screens_of_label _ _ _ _ (fun z => z.2.2) o va event hB ?_
  simp only [hva]
  exact b.tagged_right S i k hi hk hne a

omit hi hk hne in
/-- For the permuted reading the original decoder uses the recorded
sites, recovered by the inverse reordering, and the shared pair label. -/
theorem screen (hm : 2 * R ≤ m)
    (d : Fin m → Fin m → Site m V A → Site m V A → L → Bool)
    (s : Bool) (t : Records.Ticket m R (History m V A L)) :
    Screens ((records m V A L).slotLaw b.law hm s t) ((tests d).failure s t)
      Prod.fst (fun z => z.2.1) ((reading hm V A L).obs t.1 t.2.2.val.1) ∧
    Screens ((records m V A L).slotLaw b.law hm s t) ((tests d).failure s t)
      (fun z => z.2.1) Prod.fst ((reading hm V A L).obs t.1 t.2.2.val.2) := by
  rcases t with ⟨j,a,⟨⟨i,k⟩,hik⟩⟩
  have hi := site_fresh hm s j i
  have hk := site_fresh hm s j k
  have hn := site_ne j hik
  let r := (recode hm V A j).symm
  constructor
  · refine b.screens_left _ _ _ hi hk hn a _ _ (fun x => (x.1.1, x.1.2 k)) (fun _ => rfl)
      (fun x w l => d (site j i) (site j k) (r x) w.1 l ≠ s) ?_
    intro z
    simp only [Records.Tests.failure, Records.Tests.event, mem_filter, mem_univ, true_and]
    simp [tests, reading, r]
  · refine b.screens_right _ _ _ hi hk hn a _ _ (fun x => (x.1.1, x.1.2 i)) (fun _ => rfl)
      (fun x w l => d (site j i) (site j k) w.1 (r x) l ≠ s) ?_
    intro z
    simp only [Records.Tests.failure, Records.Tests.event, mem_filter, mem_univ, true_and]
    simp [tests, reading, r]

end UniversalClique.ArrayModel.Kernels
