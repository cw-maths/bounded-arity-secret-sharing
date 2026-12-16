module

public import UniversalClique.NativeData

/-!
# Reading one side of the native grid

A single tag gives the diagonal observation. For a pair, the endpoint
with just one tag supplies its indicated status, while the endpoint with
both tags supplies the full status. These conventions distinguish the
endpoints without imposing an order on physical roles.
-/

@[expose] public section
noncomputable section

namespace UniversalClique.Native

open Finset
open scoped Classical

variable {W P S : Type} (m : Data W P S) (σ : Bool)

def sideObserved (w : W) (A : Finset (P × Bool)) (r : Block S) : Prop :=
  ∃ x b y c, (x,b) ∈ A ∧ (x,!b) ∉ A ∧ (y,c) ∈ A ∧
    (A = {(x,b)} ∨ ((y,false) ∈ A ∧ c = true)) ∧
    block m w x y (b || σ) (c || σ) = r

def sideValue {X : Type} (p : X → Prop) : Option X :=
  if h : ∃! x, p x then some h.choose else none

private theorem sideValue_eq {X : Type} (p : X → Prop) (x : X)
    (hx : p x) (hu : ∀ y, p y → y = x) : sideValue p = some x := by
  have h : ∃! y, p y := ⟨x,hx,hu⟩
  rw [sideValue,dite_eq_left h,hu _ h.choose_spec.1]

def side (w : W) (A : Finset (P × Bool)) : Option (Block S) :=
  sideValue (sideObserved m σ w A)

theorem side_single (w : W) (x : P) (b : Bool) :
    side m σ w {(x,b)} = some (block m w x x (b || σ) (b || σ)) := by
  refine sideValue_eq _ _ ⟨x,b,x,b,mem_singleton_self _,?_,mem_singleton_self _,Or.inl rfl,rfl⟩ ?_
  · cases b <;> simp
  rintro r ⟨u,a,v,c,hu,_,hv,_,rfl⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hu)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hv)
  rfl

theorem side_pair [DecidableEq P] (w : W) (x y : P) (b : Bool) (h : x ≠ y) :
    side m σ w {(x,b),(y,false),(y,true)} = some (block m w x y (b || σ) true) := by
  refine sideValue_eq _ _ ⟨x,b,y,true,by simp,?_,by simp,Or.inr ⟨by simp,rfl⟩,rfl⟩ ?_
  · cases b <;> simp [h]
  rintro r ⟨u,a,v,c,hu,hn,hv,hb,rfl⟩
  have hs : (u,a) = (x,b) := by
    rcases mem_insert.mp hu with e | he
    · exact e
    have hy : u = y := by
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at he
      exact he.elim And.left And.left
    subst u
    cases a <;> simp at hn
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  rcases hb with he|⟨ht,rfl⟩
  · have hm : (y,true) ∈ ({(u,a)} : Finset (P × Bool)) := he ▸ (by simp)
    exact (h (Prod.mk.inj (mem_singleton.mp hm)).1.symm).elim
  have hy : v = y := by
    cases a
    · simpa using hv
    · simpa using ht
  subst v
  rfl

private theorem mem_tag (A : Finset (P × Bool)) (f : P ↪ P) (x : P) (b : Bool) :
    (f x,b) ∈ A.map (Function.Embedding.prodMap f (Function.Embedding.refl Bool)) ↔
      (x,b) ∈ A :=
  mem_map' (Function.Embedding.prodMap f (Function.Embedding.refl Bool)) (a := (x,b))

theorem side_congr (w w' : W) (A : Finset (P × Bool)) (f : P ↪ P)
    (h : ∀ x b, (x,b) ∈ A → ∀ y c, (y,c) ∈ A →
      block m w x y (b || σ) (c || σ) = block m w' (f x) (f y) (b || σ) (c || σ)) :
    side m σ w A =
      side m σ w' (A.map (Function.Embedding.prodMap f (Function.Embedding.refl Bool))) := by
  let e := Function.Embedding.prodMap f (Function.Embedding.refl Bool)
  have he (x : P) (b : Bool) : A.map e = {(f x,b)} ↔ A = {(x,b)} := by
    rw [show ({(f x,b)} : Finset (P × Bool)) = ({(x,b)} : Finset (P × Bool)).map e from
      (map_singleton e (x,b)).symm]
    exact (map_injective e).eq_iff
  apply congrArg sideValue
  funext r
  apply propext
  constructor
  · rintro ⟨x,b,y,c,hx,hn,hy,hs,eq⟩
    refine ⟨f x,b,f y,c,(mem_tag A f x b).mpr hx,mt (mem_tag A f x _).mp hn,
      (mem_tag A f y c).mpr hy,?_,(h _ _ hx _ _ hy).symm.trans eq⟩
    exact hs.imp (he x b).mpr fun hh => ⟨(mem_tag A f y false).mpr hh.1,hh.2⟩
  rintro ⟨u,b,v,c,hu,hn,hv,hs,eq⟩
  obtain ⟨⟨x,b'⟩,hx,hxb⟩ := mem_map.mp hu
  obtain ⟨⟨y,c'⟩,hy,hyc⟩ := mem_map.mp hv
  change (f x,b') = (u,b) at hxb
  change (f y,c') = (v,c) at hyc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hyc
  exact ⟨x,b',y,c',hx,mt (mem_tag A f x _).mpr hn,hy,
    hs.imp (he x b').mp fun hh => ⟨(mem_tag A f y false).mp hh.1,hh.2⟩,
    (h _ _ hx _ _ hy).trans eq⟩

end UniversalClique.Native
