import Finite
/- Local graph model. Hubs are the labels of the directed ring edges. The label of
a nonhub is outside U unless its hub-neighbourhood is exactly one of those pairs. -/
namespace Even
open Classical
noncomputable section
abbrev Edge := Nat × Nat

def ends : List Edge → List Nat
  | [] => []
  | e::m => e.1 :: e.2 :: ends m

structure Core where
  adj : Nat → Nat → Prop
  sym : ∀ {x y}, adj x y → adj y x
  ir : ∀ {x}, ¬adj x x
  U : List Nat
  nd : U.Nodup
  size : 3 ≤ U.length
  nxt : Nat → Nat
  prv : Nat → Nat
  step : ∀ {x}, x ∈ U → nxt x ∈ U
  move : ∀ {x}, x ∈ U → nxt x ≠ x
  back : ∀ {x}, x ∈ U → prv x ∈ U
  invert : ∀ {x}, x ∈ U → nxt (prv x) = x
  turn : ∀ {x}, x ∈ U → prv x ≠ x
  label : Nat → Nat
  exactPair : ∀ {x i}, x ∉ U → i ∈ U →
    (label x = i ↔ ∀ u ∈ U, adj x u ↔ u = i ∨ u = nxt i)

namespace Core
variable (G : Core)
def classed (x : Nat) := x ∉ G.U ∧ G.label x ∈ G.U
def ordinary (C : List Nat) (x : Nat) :=
  G.classed x ∧ G.label x ∈ C ∧ G.nxt (G.label x) ∈ C
def hubs (C : List Nat) := pick C (fun x => x ∈ G.U)
def reg (C : List Nat) := pick C (G.ordinary C)
def tags (C : List Nat) := (G.reg C).map G.label
def plain (C : List Nat) := ∀ x ∈ C, x ∉ G.U → G.label x ∈ G.U
def allHubs (C : List Nat) := G.U ⊆ C
def transv (C : List Nat) := G.allHubs C ∧ ∀ i ∈ G.U, ∃ x ∈ C, x ∉ G.U ∧ G.label x=i
def independent := ∀ x ∈ G.U, ∀ y ∈ G.U, ¬G.adj x y

/-- An induced cycle of length 2k as a connected two-regular vertex set.
The routine alternating perfect matching is supplied explicitly as a witness. -/
structure Cycle (C : List Nat) : Prop where
  nd : C.Nodup
  len : C.length = 2*G.U.length
  two : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧
    ∀ v ∈ C, G.adj x v ↔ v = y ∨ v = z
  connected : ∀ p : Nat → Prop, (∃ x ∈ C, p x) →
    (∀ x ∈ C, p x → ∀ y ∈ C, G.adj x y → p y) → ∀ y ∈ C, p y
  pairing : ∃ m : List Edge, C.Perm (ends m) ∧ ∀ e ∈ m, G.adj e.1 e.2

variable {G} {C : List Nat}
theorem support {x : Nat} (a : G.classed x) {u : Nat} (hu : u ∈ G.U) :
    G.adj x u ↔ u=G.label x ∨ u=G.nxt (G.label x) :=
  (G.exactPair a.1 a.2).mp rfl u hu

theorem left {x : Nat} (a : G.classed x) : G.adj x (G.label x) :=
  (support a a.2).mpr (Or.inl rfl)
theorem right {x : Nat} (a : G.classed x) : G.adj x (G.nxt (G.label x)) :=
  (support a (G.step a.2)).mpr (Or.inr rfl)

namespace Cycle
variable (c : G.Cycle C)
include c
theorem sat {x y z : Nat} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (ne : y≠z) (e1 : G.adj x y) (e2 : G.adj x z) {v : Nat} (hv : v ∈ C)
    (e : G.adj x v) : v=y ∨ v=z := by
  obtain ⟨a,_,b,_,_,h⟩ := c.two x hx
  have h1 := (h y hy).mp e1
  have h2 := (h z hz).mp e2
  have h3 := (h v hv).mp e
  omega

theorem closed {S : List Nat} (p : ∃ x ∈ C, x ∈ S)
    (h : ∀ x ∈ C, x ∈ S → ∀ y ∈ C, G.adj x y → y ∈ S)
    (hs : S.length < 6) : False := by
  have sub : C ⊆ S := fun {y} hy => c.connected _ p h y hy
  have z := c.nd.length_le_of_subset sub
  have a := G.size
  have b := c.len
  omega

theorem triangle {x y z : Nat} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (e1 : G.adj x y) (e2 : G.adj y z) (e3 : G.adj z x) : False := by
  apply c.closed (S:=[x,y,z]) ⟨x,hx,by simp⟩ _ (by simp)
  intro u hu h v hv e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with rfl|rfl|rfl
  · have hn : y ≠ z := fun he => G.ir (he ▸ e2)
    have g := c.sat hu hy hz hn e1 (G.sym e3) hv e
    omega
  · have hn : x ≠ z := fun he => G.ir (he ▸ e3)
    have g := c.sat hu hx hz hn (G.sym e1) e2 hv e
    omega
  · have hn : x ≠ y := fun he => G.ir (he ▸ e1)
    have g := c.sat hu hx hy hn e3 (G.sym e2) hv e
    omega

theorem rectangle {x y a b : Nat} (hx : x ∈ C) (hy : y ∈ C) (ha : a ∈ C)
    (hb : b ∈ C) (hab : a≠b) (xa : G.adj x a) (xb : G.adj x b)
    (ya : G.adj y a) (yb : G.adj y b) : x=y := by
  by_cases hxy : x=y
  · exact hxy
  exfalso
  apply c.closed (S:=[x,y,a,b]) ⟨x,hx,by simp⟩ _ (by simp)
  intro u hu h v hv e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with rfl|rfl|rfl|rfl
  · have g := c.sat hu ha hb hab xa xb hv e
    omega
  · have g := c.sat hu ha hb hab ya yb hv e
    omega
  · have g := c.sat hu hx hy hxy (G.sym xa) (G.sym ya) hv e
    omega
  · have g := c.sat hu hx hy hxy (G.sym xb) (G.sym yb) hv e
    omega

theorem ordinarySat {x u : Nat} (hx : x ∈ C) (ho : G.ordinary C x)
    (hu : u ∈ C) (e : G.adj x u) : u ∈ G.U := by
  rcases c.sat hx ho.2.1 ho.2.2 (G.move ho.1.2).symm (left ho.1) (right ho.1) hu e with g|g
  · exact g.symm ▸ ho.1.2
  · exact g.symm ▸ G.step ho.1.2

theorem regInj (x : Nat) (hx : x ∈ G.reg C)
    (y : Nat) (hy : y ∈ G.reg C) (e : G.label x = G.label y) : x=y := by
  obtain ⟨hxc,ox⟩ := memPick.mp hx
  obtain ⟨hyc,oy⟩ := memPick.mp hy
  apply c.rectangle hxc hyc ox.2.1 ox.2.2 (G.move ox.1.2).symm (left ox.1) (right ox.1)
  · rw [e]; exact left oy.1
  · rw [e]; exact right oy.1

theorem tagsNodup : (G.tags C).Nodup := ndMap (ndPick _ c.nd) c.regInj

omit c in
theorem tagsSub : G.tags C ⊆ G.U := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact (memPick.mp hx).2.1.2

omit c in
theorem tagsHit {u i : Nat} (hi : i ∈ G.tags C) (hu : u=i ∨ u=G.nxt i) :
    ∃ x ∈ G.reg C, G.label x=i ∧ G.adj x u := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,o⟩ := memPick.mp hx
  refine ⟨x,hx,rfl,?_⟩
  rcases hu with rfl|rfl
  · exact left o.1
  · exact right o.1

omit c in
theorem tagsEndpoints {i : Nat} (hi : i ∈ G.tags C) : i ∈ C ∧ G.nxt i ∈ C := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact (memPick.mp hx).2.2

theorem qle : (G.reg C).length ≤ G.U.length := by
  have h := c.tagsNodup.length_le_of_subset tagsSub
  simpa [tags] using h

theorem qfull (h : G.U.length ≤ (G.reg C).length) : G.transv C := by
  have f := full c.tagsNodup tagsSub (by simpa [tags] using h)
  refine ⟨fun {_} hi => (tagsEndpoints (f hi)).1,?_⟩
  intro i hi
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (f hi)
  exact ⟨x,(memPick.mp hx).1,(memPick.mp hx).2.1.1,e⟩

theorem sBound : (G.hubs C).length ≤ G.U.length :=
  (ndPick _ c.nd).length_le_of_subset (fun _ h => (memPick.mp h).2)

theorem ifPlain (p : G.plain C) (s : G.allHubs C) : G.transv C := by
  apply c.qfull
  have h := complement C (fun x => x ∈ G.U)
  have j : pick C (fun x => x ∉ G.U) ⊆ G.reg C := by
    intro x hx
    obtain ⟨a,b⟩ := memPick.mp hx
    have hlabel := p x a b
    exact memPick.mpr ⟨a,⟨b,hlabel⟩,s hlabel,s (G.step hlabel)⟩
  have a := (ndPick _ c.nd).length_le_of_subset j
  have b := c.sBound
  unfold hubs at b
  have z := c.len
  omega
end Cycle
end Core
end
end Even
