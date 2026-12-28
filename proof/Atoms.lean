import Rare
namespace Even
open Classical
noncomputable section


/- A finite loopless multigraph presented by two incidence lists. Edge
identifiers in A need not be ordered or disjoint from the vertex identifiers
in X, because their types of use are independent. Multiplicity is weight. -/
def properEnds (X : List Nat) (I : Nat → Nat → Prop) (e : Nat) :=
  ∃ x∈X, ∃ y∈X, x≠y ∧ ∀ z∈X, I e z ↔ z=x ∨ z=y

structure Net where
  X : List Nat
  A : List Nat
  nx : X.Nodup
  na : A.Nodup
  I : Nat → Nat → Prop
  two : ∀ e∈A, properEnds X I e

namespace Net
variable (W : Net)
def block (x y : Nat) := pick W.A (fun e => W.I e x ∧ W.I e y)

/-- k vertices, k edge identifiers and connected degree two. An unoriented
cycle is counted by its edge set. When k ≥ 3 no parallel pair can occur. -/
structure ring (k : Nat) (B Y : List Nat) : Prop where
  b : B⊆W.A
  y : Y⊆W.X
  ndB : B.Nodup
  ndY : Y.Nodup
  lenB : B.length=k
  lenY : Y.length=k
  supports : ∀ e∈B, ∀ v∈W.X, W.I e v → v∈Y
  two : ∀ v∈Y, (pick B (fun e => W.I e v)).length = 2
  connected : ∀ p : Nat → Prop, (∃ x∈Y, p x) →
    (∀ x∈Y, p x → ∀ e∈B, W.I e x → ∀ y∈Y, W.I e y → p y) → ∀ x∈Y, p x

structure packing (k : Nat) (F : List (List Nat)) : Prop where
  nd : distinctSets F
  sound : ∀ B∈F, ∃ Y, W.ring k B Y

def heavy {k : Nat} (T : Nat) (o : Order k) :=
  o.U⊆W.X ∧ ∀ i∈o.U, T*W.A.length ≤ T*k*(W.block i (o.nxt i)).length+W.A.length

end Net

namespace Host
variable (H : Host) (X : List Nat) (R : Nat)
def atoms := pick H.V (fun e => e∉X ∧ properEnds X H.adj e)
def network : Net where
  X := H.big R
  A := H.atoms (H.big R)
  nx := ndPick _ H.nd
  na := ndPick _ H.nd
  I := H.adj
  two := fun _ h => (memPick.mp h).2.2

def low (X C : List Nat) := pick C (fun e => e∉X)
def high (X C : List Nat) := pick C (fun e => e∈X)

structure regular (k : Nat) (C : List Nat) : Prop where
  sub : C ⊆ H.V
  c : H.cycle k C
  sep : ¬H.cheap R C
  keep : ¬H.rare (H.big R) k C

variable {H X R} {k : Nat} {C : List Nat}

/-- Excluding three high neighbors turns exact pairs in the cycle
into exact pairs in the entire large-vertex set. -/
theorem twoInX {e a b : Nat} (ev : e∈H.V) (fresh : e∉H.seed X)
    (ha : a∈X) (hb : b∈X) (ab : a≠b) (ea : H.adj e a) (eb : H.adj e b) :
    ∀ v∈X, H.adj e v ↔ v=a ∨ v=b := by
  intro v hv
  constructor
  · intro h
    by_cases yes : v=a ∨ v=b
    · exact yes
    · have t : e∈H.three a b v :=
        memPick.mpr ⟨ev,ab,by omega,by omega,ea,eb,h⟩
      exact False.elim (fresh (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨v,hv,t⟩⟩⟩)))
  · rintro (rfl|rfl)
    · exact ea
    · exact eb

namespace regular
variable (t : H.regular R k C)
include t

theorem otherHigh {e v : Nat} (h : e∈low (H.big R) C) (vc : v∈C) (ev : H.adj e v) :
    v∈high (H.big R) C := by
  refine memPick.mpr ⟨vc,?_⟩
  by_cases a : v∈H.big R
  · exact a
  exact False.elim (t.sep ⟨e,(memPick.mp h).1,v,vc,ev,(memPick.mp h).2,a⟩)

theorem degreeLow (e : Nat) (h : e∈low (H.big R) C) :
    (pick (high (H.big R) C) (H.adj e)).length = 2 := by
  obtain ⟨a,ac,b,bc,n,f⟩ := t.c.two _ (memPick.mp h).1
  exact pickTwo (ndPick _ t.c.nd) (t.otherHigh h ac ((f a ac).mpr (Or.inl rfl)))
    (t.otherHigh h bc ((f b bc).mpr (Or.inr rfl))) n
    (fun v hv => f v (memPick.mp hv).1)

/-- Saturation of the incidence bound forces exact alternation. -/
theorem alternate :
    let B := low (H.big R) C
    let Y := high (H.big R) C
    B.length=k ∧ Y.length=k ∧ B ⊆ H.rest (H.big R) C ∧
    ∀ v∈Y, (pick B (fun e => H.adj e v)).length=2 := by
  let X := H.big R
  let B := low X C
  let Y := high X C
  let f := fun e v => one (H.adj e v)
  let g := fun v => (pick B (fun e => H.adj e v)).length
  have cap : ∀ v∈Y, g v ≤ 2 := by
    intro v h
    have sub : pick B (fun e => H.adj e v) ⊆ pick C (H.adj v) := by
      intro e he
      obtain ⟨eb,a⟩ := memPick.mp he
      exact memPick.mpr ⟨(memPick.mp eb).1,H.sym a⟩
    obtain ⟨a,ac,b,bc,n,r⟩ := t.c.two v (memPick.mp h).1
    rw [←pickTwo t.c.nd ac bc n r]
    exact (ndPick _ (ndPick _ t.c.nd)).length_le_of_subset sub
  have eq : total Y g = 2*B.length := by
    calc
      _ = total Y (fun v => total B (fun e => f e v)) :=
        totalEq fun v _ => (totalPick B (fun e => H.adj e v)).symm
      _ = total B (fun e => total Y (f e)) := (totalFlip B Y f).symm
      _ = total B (fun _ => 2) :=
        totalEq fun e he => (totalPick Y (H.adj e)).trans (t.degreeLow e he)
      _ = _ := totalConst B 2
  have bd := totalMono (g:=fun _ => 2) cap
  rw [totalConst,eq] at bd
  have sub : H.rest X C ⊆ B := by
    intro e he
    obtain ⟨ec,ex⟩ := memPick.mp he
    exact memPick.mpr ⟨ec,fun a => ex (List.mem_append_left _ a)⟩
  have b : (H.rest X C).length ≤ B.length := (ndPick _ t.c.nd).length_le_of_subset sub
  have j : k ≤ (H.rest X C).length := Nat.le_of_not_lt t.keep
  have l : Y.length+B.length=2*k := (complement C (fun x => x∈X)).trans t.c.len
  change B.length=k ∧ Y.length=k ∧ B ⊆ H.rest X C ∧ ∀ v∈Y, g v=2
  exact ⟨by omega,by omega,full (ndPick _ t.c.nd) sub (by omega),
    fun v hv => (totalTight (g:=fun _ => 2) cap (by rw [totalConst,eq]; omega) v hv).symm⟩

end regular
end Host
end
end Even
