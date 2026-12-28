import Host
/- Global reduction to raw common-neighbour stability and elementary
   planar graph facts. This file contains no assertions of those inputs. -/
namespace Even
open Classical
noncomputable section

/-- A cycle order of k distinct hubs, encoded by successor and predecessor.
No hypothesis about edges of the host appears here. -/
structure Order (k : Nat) where
  U : List Nat
  nd : U.Nodup
  len : U.length=k
  nxt : Nat → Nat
  prv : Nat → Nat
  step : ∀ {x}, x ∈ U → nxt x ∈ U
  move : ∀ {x}, x ∈ U → nxt x ≠ x
  noDigon : ∀ {x}, x ∈ U → nxt (nxt x) ≠ x
  back : ∀ {x}, x ∈ U → prv x ∈ U
  invert : ∀ {x}, x ∈ U → nxt (prv x) = x
  inverse : ∀ i ∈ U, prv (nxt i)=i
  orbit : ∀ p : Nat → Prop, (∃ x ∈ U, p x) →
    (∀ i ∈ U, p i → p (nxt i)) → ∀ i ∈ U, p i

namespace Order
variable {k : Nat} (o : Order k) (H : Host)
def pair (x i : Nat) := ∀ u∈o.U, H.adj x u ↔ u=i ∨ u=o.nxt i

theorem unique {x i j : Nat} (hi : i∈o.U) (hj : j∈o.U) (a : o.pair H x i)
    (b : o.pair H x j) : i=j := by
  have e := (b i hi).mp ((a i hi).mpr (Or.inl rfl))
  have f := (a j hj).mp ((b j hj).mpr (Or.inl rfl))
  rcases e with h|h
  · exact h
  rcases f with g|g
  · exact g.symm
  · exact False.elim (o.noDigon hi (by rw [←g,←h]))

def tag (x : Nat) :=
  if h : ∃ i∈o.U, o.pair H x i then h.choose else o.U.sum+1

theorem outsideTag (S : List Nat) {a : Nat} (h : a∈S) : a≤S.sum := by
  have z := permSum (List.perm_cons_erase h)
  rw [List.sum_cons] at z
  omega

theorem tagIff {x i : Nat} (hi : i∈o.U) : o.tag H x=i ↔ o.pair H x i := by
  unfold tag
  split
  next e =>
    obtain ⟨a,b⟩ := e.choose_spec
    exact ⟨fun h => h ▸ b,fun m => o.unique H a hi b m⟩
  next e =>
    have j := outsideTag _ hi
    exact ⟨fun _ => by omega,fun a => False.elim (e ⟨i,hi,a⟩)⟩

def toCore (k3 : 3≤k) : Core where
  adj := H.adj
  sym := H.sym
  ir := H.ir
  U := o.U
  nd := o.nd
  size := by rw [o.len]; exact k3
  nxt := o.nxt
  prv := o.prv
  step := o.step
  move := o.move
  back := o.back
  invert := o.invert
  turn := by
    intro x hx eq
    have f := o.invert hx
    rw [eq] at f
    exact o.move hx f
  label := o.tag H
  exactPair := fun _ hi => o.tagIff H hi

def common (i : Nat) := pick H.V (fun x => H.adj x i ∧ H.adj x (o.nxt i))
def largePairs (T : Nat) :=
  ∀ i∈o.U, T*H.V.length ≤ T*k*(o.common H i).length+H.V.length

theorem labelling (k3 : 3≤k) (s : o.U ⊆ H.V) : H.labels k (o.toCore H k3) :=
  ⟨rfl,o.len,s,o.inverse,o.orbit⟩

theorem rawBound (k3 : 3≤k) (q : o.largePairs H (Core.precision k)) :
    (o.toCore H k3).raw H.V := by
  intro i hi
  have a := q i hi
  change Core.precision o.U.length * H.V.length ≤
    Core.precision o.U.length * o.U.length * (o.common H i).length + H.V.length
  rw [o.len]
  exact a
end Order

/-- Weak form of Lou, Song, Yan and Zhou, arXiv:2612.20698v1, Thm 3.8.
At near-optimal density only large pairwise codegrees are required.
The induced threshold implies the ordinary threshold, so this implication is weaker. -/
def Stability (P : Host → Prop) (k : Nat) :=
  ∀ T : Nat, 0<T → ∃ Q : Nat, 0<Q ∧ ∃ N : Nat, ∀ H : Host, P H →
    N≤H.V.length → qualifies k H.V.length (H.value k) Q →
    ∃ o : Order k, o.U ⊆ H.V ∧ o.largePairs H T

/-- The complete conclusion for each host, including the implications in both
directions. The separate question of attaining both values within P requires
two example hosts from that class. -/
def Classification (H : Host) (k : Nat) (p : Profile) :=
  H.value k ≤ p.best ∧
  (H.value k=p.best ↔ H.best k p) ∧
  (¬H.best k p → H.value k+p.gap ≤ p.best) ∧
  (H.value k+p.gap=p.best ↔ H.second k p)

theorem reduceHost {k : Nat} (k3 : 3≤k) {H : Host} (sparse : H.sparse)
    {p : Profile} (l : p.parts.length=k) (s : p.parts.sum+k=H.V.length)
    (b : Core.threshold k ≤ H.V.length)
    (get : p.best ≤ H.value k+p.gap →
      ∃ o : Order k, o.U ⊆ H.V ∧ o.largePairs H (Core.precision k)) :
    Classification H k p := by
  have gp := p.gapPos
  by_cases j : p.best ≤ H.value k + p.gap
  · obtain ⟨o,sub,h⟩ := get j
    let G := o.toCore H k3
    have label : H.labels k G := o.labelling H k3 sub
    obtain ⟨minor,five,edgeBudget⟩ := sparse G label.adj
    have v : G.inGraph H.V := by
      intro x y e
      rw [label.adj] at e
      exact H.closed x y e
    have len := label.len
    obtain ⟨m,E,S,pools,close,f⟩ := Core.closeOfRaw (p:=p) H.nd label.inside minor v edgeBudget
      (l.trans len.symm) (by rw [len,s]) (by rw [len]; exact b) (o.rawBound H k3 h)
    have lin := Core.forests H.nd minor five label.tour f
    obtain ⟨a,h1,lo,h2⟩ := (label.census lin).topTwoClose close pools
    refine ⟨a,⟨?_,Host.attainsBest⟩,?_,⟨?_,Host.attainsSecond⟩⟩
    · intro e
      exact ⟨G,label,f,lin,h1.mp e⟩
    · intro no
      exact lo (fun z => no ⟨G,label,f,lin,z⟩)
    · intro e
      exact ⟨G,label,f,lin,h2.mp e⟩
  · exact ⟨by omega,⟨fun _ => by omega,Host.attainsBest⟩,fun _ => by omega,
      ⟨fun _ => by omega,Host.attainsSecond⟩⟩

/-- All-host exact bounds and equality cases after the standard sparse-host
facts and raw stability. The threshold can depend on k. -/
theorem eventualClassification {P : Host → Prop} (k : Nat) (k3 : 3≤k)
    (facts : ∀ H, P H → H.sparse) (stability : Stability P k) :
    ∃ N : Nat, ∀ H : Host, P H → N ≤ H.V.length →
      ∀ p : Profile, p.parts.length=k → p.parts.sum+k=H.V.length →
        Classification H k p := by
  obtain ⟨Q,_,N,stable⟩ := stability (Core.precision k) (by unfold Core.precision; omega)
  refine ⟨N+Core.threshold k+margin k Q,?_⟩
  intro H hp large p l s
  apply reduceHost k3 (facts H hp) l s (by omega)
  intro a
  exact stable H hp (by omega) (profileQualifies k3 l s (by omega) a)
end
end Even
#print axioms Even.eventualClassification
