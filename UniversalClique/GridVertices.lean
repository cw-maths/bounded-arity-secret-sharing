module

public import UniversalClique.GridFactor
public import UniversalClique.LocalProducts
public import UniversalClique.KernelProduct
public import UniversalClique.EdgeError

/-!
# Finite vertex independence from exchangeability

Keep the whole outside array through a chosen layer. Exchanging all
other live rows into the next layer makes their site marks visible
while leaving the distinguished site and the old outside array fixed.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Grid

open FiniteScore RelativeEntropy Finset
open scoped Classical

abbrev Outside (n D : ℕ) (Y : Type) := Support n D → Support n D → Option Y

instance outsideFintype (n D : ℕ) (Y : Type) [Fintype Y] : Fintype (Outside n D Y) := by
  let _ : Fintype (Support n D → Option Y) := inferInstance
  unfold Outside
  infer_instance

variable {n D : ℕ} {Ω Y V : Type} (m : Marks n D Ω Y) (φ : Y → V)

def outside (d : ℕ) (z : Ω) : Outside n D Y :=
  fun S T => if Old d S ∧ Old d T then some (m S T z) else none

def vertex (i : Fin n) (z : Ω) := φ (m (point D i) ∅ z)

def others (d : ℕ) (i : Fin n) (z : Ω) :=
  (outside m d z,fun j => if i = j then none else some (vertex m φ j z))

theorem outside_eq {d : ℕ} {x y : Ω} :
    outside m d x = outside m d y ↔ ∀ S T, Old d S → Old d T → m S T x = m S T y := by
  constructor
  · intro h S T hs ht
    simpa only [outside,ite_eq_left (And.intro hs ht),Option.some.injEq] using
      congrFun (congrFun h S) T
  intro h
  funext S T
  by_cases he : Old d S ∧ Old d T
  · simp only [outside,ite_eq_left he,h S T he.1 he.2]
  simp only [outside,ite_eq_right he]

theorem outside_mono {d e : ℕ} (h : d ≤ e) : Reads (outside m e) (outside m d) :=
  fun _ _ he => (outside_eq m).mpr fun S T hs ht =>
    (outside_eq m).mp he S T (old_mono h hs) (old_mono h ht)

theorem others_read (d : ℕ) (i j : Fin n) (h : i ≠ j) :
    Reads (others m φ d i) (vertex m φ j) := by
  intro x y he
  simpa only [others,ite_eq_right h,Option.some.injEq] using congrFun (congrArg Prod.snd he) j

theorem vertex_step [Fintype Ω] (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hs : Grid.Exchangeable p m) (d : Fin D) (i : Fin n) (a : V) (f : Ω → ℝ)
    (hr : Reads (others m φ d.val i) f) (hb : ∀ z, |f z| ≤ 1) :
    |∑ z, p z * ((atom (vertex m φ i) a z -
      kernel p (vertex m φ i) (outside m d.val) z a) * f z)| ≤
      Real.sqrt (energy p (atom (vertex m φ i) a) (outside m (d.val+1)) -
        energy p (atom (vertex m φ i) a) (outside m d.val)) := by
  obtain ⟨σ,hpσ,hm⟩ := hs (exchange i d) (exchange i d)
  have hfix (z) : outside m d.val (σ z) = outside m d.val z := by
    refine (outside_eq m).mpr fun S T hS hT => ?_
    have hv : Visible i i d.val S T := Or.inl ⟨fun x hx => Or.inl (hS x hx),hT⟩
    rw [hm,(fix_visible d hv).1,(fix_visible d hv).2]
  have he (z) : vertex m φ i (σ z) = vertex m φ i z := by
    simp only [vertex,hm,fix_point,show rename (exchange i d) ∅ = ∅ by simp [rename]]
  have hf : Reads (outside m (d.val+1)) (f ∘ σ) := by
    intro x y hxy
    apply hr (σ x) (σ y)
    refine Prod.ext ?_ (funext fun j => ?_)
    · exact (hfix x).trans ((outside_mono m (Nat.le_succ _) x y hxy).trans (hfix y).symm)
    by_cases hj : i = j
    · simp only [others,ite_eq_left hj]
    have hj' : Old (d.val+1) (rename (exchange i d) (point D j)) := by
      rw [point,rename,map_singleton]
      intro z hz
      rw [mem_singleton.mp hz]
      exact exchange_other i d hj
    have ht : Old (d.val+1) (rename (exchange i d) ∅) := by simp [Old,rename]
    simp only [others,ite_eq_right hj,vertex,hm,(outside_eq m).mp hxy _ _ hj' ht]
  simpa only [kernel,one_mul] using swap_bound p (atom (vertex m φ i) a)
    (outside m d.val) (outside m (d.val+1)) f σ hp hp1 hpσ
    (fun z => by simp only [atom,he]) hfix hf (outside_mono m (Nat.le_succ _)) hb zero_le_one

private theorem same_tv {X : Type} {F G : Fintype X} {p q r : X → ℝ} (h : q = r) :
    @MergeUpper.tv X F p q = @MergeUpper.tv X G p r := by
  rw [Subsingleton.elim F G,h]

/-- The depth bound depends on the vertex alphabet, the number of
targets and the starting depth, independently of the outside alphabet. -/
theorem vertex_factor (n : ℕ) (V : Type) [Fintype V] [Nonempty V]
    (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, e < N ∧ ∀ D ≥ N, ∀ (Ω Y : Type) [Fintype Ω] [Fintype Y]
      (p : Ω → ℝ) (m : Marks n D Ω Y) (φ : Y → V), (∀ z, 0 ≤ p z) →
      (∑ z, p z = 1) → Grid.Exchangeable p m →
      ∃ (d : ℕ) (k : Outside n D Y → Fin n → V → ℝ), e ≤ d ∧ d < N ∧
        (∀ t i a, 0 ≤ k t i a) ∧ (∀ t i, ∑ a, k t i a = 1) ∧
        ArmRepair.err p (fun z i => vertex m φ i z) (outside m d)
          (fun t r => ∏ i, k t i (r i)) ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := tv_tolerance (Fin n) V ε hε
  obtain ⟨N,hN,H⟩ := atom_depth (Fin n) V e δ hδ
  refine ⟨N,hN,?_⟩
  intro D hD Ω Y _ _ p m φ hp hp1 hs
  obtain ⟨d,hd,hen⟩ := H Ω _ p (vertex m φ) (fun _ => outside m) hp hp1
    (fun _ _ => outside_mono m (Nat.le_succ _))
  let h := outside m d.val
  choose K he hn hn1 using fun i =>
    local_completion p hp (vertex m φ i) h h (fun _ _ hxy => hxy)
  refine ⟨d.val,fun t i => K i t,hd,d.isLt,fun _ _ _ => hn _ _ _,fun _ _ => hn1 _ _,?_⟩
  have hh := product_tv p (vertex m φ) (fun _ => h) (others m φ d.val) h (fun _ => δ) hp
    (fun i => ⟨fun _ _ he => congrArg Prod.fst he,fun j hij =>
      ⟨others_read m φ _ i j hij,fun _ _ he => congrArg Prod.fst he⟩⟩)
    (fun i a f hr hb =>
      (vertex_step m φ p hp hp1 hs ⟨d.val,d.isLt.trans_le hD⟩ i a f hr hb).trans (hen i a))
  refine le_trans (le_of_eq ?_) (hh.trans ht)
  unfold ArmRepair.err
  refine same_tv ?_
  funext w
  rw [ArmRepair.attach,marginal,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : outside m d.val z = w.2
  · simp only [h,ite_eq_left hz]
    rw [← hz]
    rcases (hp z).eq_or_lt with h0|h0
    · simp [← h0]
    exact congrArg (p z * ·) (prod_congr rfl fun i _ => congrFun (he i z h0) _)
  simp only [h,ite_eq_right hz,zero_mul]

end UniversalClique.Grid
