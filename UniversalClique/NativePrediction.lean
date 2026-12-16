module

public import UniversalClique.NativeEdges
public import UniversalClique.NativeRetained

/-!
# Four simultaneous predictions on the actual sample

The selected targets and public history are unchanged across predictions.
Only the arguments available to a local kernel vary with the projection.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Grid ArmRepair FiniteScore
open scoped Classical

private theorem align {Ω X U H : Type} [Fintype Ω] {a b : Fintype X} {c d : Fintype H}
    {p : Ω → ℝ} {x : Ω → X} {r : Ω → H} {l : H → U} {ε : ℝ}
    (h : @Predicts Ω X U _ a H c p x r l ε) : @Predicts Ω X U _ b H d p x r l ε := by
  rwa [Subsingleton.elim b a,Subsingleton.elim d c]

variable {d R n D : ℕ} {W P S : Type} [DecidableEq P] [Inhabited S]
    (m : Data W P S) (hd : d ≤ R) (f : Slots n D ↪ Slots 1 R) (l : ℕ)

def retained (ij : Pair n) :=
  rest (fun z => (history m hd f l z,vertices m hd f z)) (edges m f) ij

omit [DecidableEq P] in
private theorem see_local {A B : Type} (s : Mode) (i j : Fin n) (π : Equiv.Perm (Slots 1 R))
    (hfix : ∀ x, SlotPast d x → π x = x)
    (hi : π (target f i) = .inl (live R 0)) (hj : π (target f j) = .inr (live R 0))
    (u : Vertex d S → A) (v : Vertex d S → B)
    (hu : ∀ a b, u a = u b → a s.1 = b s.1) (hv : ∀ a b, v a = v b → a s.2 = b s.2) :
    Reads (fun z => (history m hd f l (move π z),
      u (vertices m hd f (move π z) i),v (vertices m hd f (move π z) j)))
      (view (sampleMarks (panel m s)) 0 0 d) := by
  intro z z' he
  obtain ⟨hb,hr⟩ := Prod.mk.inj he
  obtain ⟨hx,hy⟩ := Prod.mk.inj hr
  have h : prior m hd (move π z) = prior m hd (move π z') := history_back m hd f l _ _ hb
  rw [move_prior m hd π hfix,move_prior m hd π hfix] at h
  rw [move_vertex m f hd π hfix i _ hi,move_vertex m f hd π hfix i _ hi] at hx
  rw [move_vertex m f hd π hfix j _ hj,move_vertex m f hd π hfix j _ hj] at hy
  exact projected_view m s hd z z' h (hu _ _ hx) (hv _ _ hy)

private theorem see_rest (s : Mode) (i j : Fin n) (hij : i < j) (π : Equiv.Perm (Slots 1 R))
    (hfix : ∀ x, SlotPast d x → π x = x)
    (hi : π (target f i) = .inl (live R 0)) (hj : π (target f j) = .inr (live R 0))
    (ho : ∀ x, x ≠ .inl (live D i) → x ≠ .inl (live D j) →
      SlotPast (d+(D+1)*n) (π (f x))) :
    Reads (records (sampleMarks (panel m s)) (d+(D+1)*n))
      (fun z => retained m hd f l (i,j) (move π z)) := by
  intro z z' hr
  obtain ⟨hb,hv⟩ := retained_eq (l := l) hd f π i j hfix hi hj ho hr
  refine Prod.ext (Prod.ext hb hv) ?_
  funext a k
  by_cases hk : k = (i,j)
  · subst k
    simp only [retained,rest,Function.update_self]
  simp only [retained,rest,Function.update_of_ne hk]
  exact retained_edges f π hij hi hj ho hr k hk

variable [Fintype W] [Fintype P] [Fintype S] {p : W → ℝ} {ε : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hf : Placed d f)
    (he : ∀ s : Mode, Projected (uniform 1 R P p) (sampleMarks (panel m s))
      output d ((D+1)*n) ε)

include hp hf he

set_option synthInstance.maxSize 4096

theorem predict_block {A B : Type} (s : Mode) (i j : Fin n) (hij : i < j)
    (u : Vertex d S → A) (v : Vertex d S → B)
    (hu : ∀ a b, u a = u b → a s.1 = b s.1) (hv : ∀ a b, v a = v b → a s.2 = b s.2) :
    Predicts (uniform 1 R P p) (liveBlock m f s (i,j)) (retained m hd f l (i,j))
      (fun t => (t.1.1,u (t.1.2 i),v (t.1.2 j))) ε := by
  obtain ⟨π,hfix,hi,hj,ho⟩ := hf.perm i j hij.ne
  refine (he s).predicts hp π _ _ _ ?_ (see_local m hd f l s i j π hfix hi hj u v hu hv)
    (see_rest m hd f l s i j hij π hfix hi hj ho)
  intro z
  rw [output_edge]
  exact congrArg₂ (fun a b => block m z.1 (z.2 a) (z.2 b) s.1 s.2) hi hj

theorem four_predictions (ij : Pair n) (hij : ij.1 < ij.2) :
    Four (uniform 1 R P p) (history m hd f l) (vertices m hd f) (fun a => a false)
      (edges m f) Prod.fst ij ε := by
  rcases ij with ⟨i,j⟩
  have ht := predict_block m hd f l hp hf he (true,true) i j hij id id
    (fun _ _ h => congrFun h true) (fun _ _ h => congrFun h true)
  have ha := predict_block m hd f l hp hf he (true,false) i j hij id (fun a => a false)
    (fun _ _ h => congrFun h true) (fun _ _ h => h)
  have hb := predict_block m hd f l hp hf he (false,true) i j hij (fun a => a false) id
    (fun _ _ h => h) (fun _ _ h => congrFun h true)
  have hc := predict_block m hd f l hp hf he (false,false) i j hij
    (fun a => a false) (fun a => a false) (fun _ _ h => h) (fun _ _ h => h)
  have hy (z : Sample W P R) : edges m f z (i,j) = tile (liveBlock m f (true,true) (i,j) z) :=
    ite_eq_left hij
  refine ⟨?_,?_,?_,?_⟩
  · simp only [hy]
    exact align (ht.map tile)
  · simp only [hy]
    exact align (ha.map (fun t => (tile t).1))
  · simp only [hy]
    exact align (hb.map (fun t => (tile t).2.1))
  · simp only [hy]
    exact align (hc.map (fun t => (tile t).1.1))

end UniversalClique.Native
