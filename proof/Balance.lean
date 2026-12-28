import Finite
/- Exact integer product optimization and the second-level tie structure. -/
namespace Even
open Classical

def positive (a : List Nat) := ∀ x ∈ a, 0 < x
def balanced (a : List Nat) := ∀ x ∈ a, ∀ y ∈ a, x ≤ y+1

theorem posProd {a : List Nat} (p : positive a) : 0 < a.prod := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons x a ih =>
    exact Nat.mul_pos (p x (by simp)) (ih (fun z hz => p z (by simp [hz])))

theorem sumLower {a : List Nat} {m : Nat} (h : ∀ y ∈ a, m ≤ y) :
    m*a.length ≤ a.sum := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have b := h x (by simp)
    have j := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem sumUpper {a : List Nat} {m : Nat} (h : ∀ y ∈ a, y ≤ m) :
    a.sum ≤ m*a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have b := h x (by simp)
    have j := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem balancedUnique {a b : List Nat} (ba : balanced a) (bb : balanced b)
    (len : a.length=b.length) (sum : a.sum=b.sum) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    have l : b.length = 0 := len.symm
    rw [List.length_eq_zero_iff.mp l]
  | cons x a ih =>
    have mh : x ∈ b := by
      by_cases e : x ∈ b
      · exact e
      exfalso
      simp only [List.sum_cons] at sum
      simp only [List.length_cons] at len
      by_cases l : ∃ y ∈ b, y < x
      · obtain ⟨y,hy,yx⟩ := l
        have hb : ∀ z ∈ b, z ≤ x-1 := by
          intro z hz
          have he := bb z hz y hy
          have ne : z ≠ x := fun h => e (h ▸ hz)
          omega
        have r := sumUpper hb
        rw [← len,Nat.mul_succ] at r
        have s : ∀ z ∈ a, x-1 ≤ z := by
          intro z hz
          have u := ba x (by simp) z (by simp [hz])
          omega
        have t := sumLower s
        omega
      · have hb : ∀ z ∈ b, x+1 ≤ z := by
          intro z hz
          have ne : z ≠ x := fun h => e (h ▸ hz)
          have hn : ¬z < x := fun h => l ⟨z,hz,h⟩
          omega
        have r := sumLower hb
        rw [← len,Nat.mul_succ] at r
        have s : ∀ z ∈ a, z ≤ x+1 := fun z hz => ba z (by simp [hz]) x (by simp)
        have t := sumUpper s
        omega
    have pe := List.perm_cons_erase mh
    have eq := permSum pe
    have ll := pe.length_eq
    apply List.Perm.trans _ pe.symm
    apply List.Perm.cons
    apply ih
    · exact fun u hu v hv => ba u (by simp [hu]) v (by simp [hv])
    · exact fun u hu v hv => bb u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv)
    · simp only [List.length_cons] at ll len; omega
    · simp only [List.sum_cons] at eq sum; omega

def energy (a : List Nat) := (a.map (fun x => x*x)).sum

theorem gain (x d t : Nat) :
    (x+1) * ((x+d+1)*t) = x*((x+d+2)*t) + (d+1)*t := by grind

theorem decrease (x d : Nat) (r : List Nat) :
    energy ((x+1)::(x+d+1)::r) < energy (x::(x+d+2)::r) := by
  simp only [energy,List.map_cons,List.sum_cons]
  have h : x*x + (x+d+2)*(x+d+2) =
      (x+1)*(x+1) + (x+d+1)*(x+d+1) + (2*d+2) := by grind
  omega

theorem extractPair {a : List Nat} (un : ¬balanced a) :
    ∃ x d r, a.Perm (x::(x+d+2)::r) := by
  by_cases e : ∃ y ∈ a, ∃ x ∈ a, x+1 < y
  · obtain ⟨y,hy,x,hx,lt⟩ := e
    have hy' := (List.mem_erase_of_ne (show y≠x by omega)).mpr hy
    refine ⟨x,y-x-2,(a.erase x).erase y,?_⟩
    rw [show x+(y-x-2)+2=y by omega]
    exact (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  · exact False.elim (un (fun y hy x hx => Nat.le_of_not_gt (fun he => e ⟨y,hy,x,hx,he⟩)))

/-- The two greatest balanced parts and all remaining parts, with no ordering on ties. -/
structure Profile where
  u : Nat
  v : Nat
  rest : List Nat
  pos : positive (u::v::rest)
  bal : balanced (u::v::rest)
  top : v ≤ u
  other : ∀ y ∈ rest, y ≤ v

namespace Profile
variable (p : Profile)
def parts : List Nat := p.u :: p.v :: p.rest
def best := p.parts.prod
def gap := p.rest.prod
def nextSizes (a : List Nat) :=
  ∃ x, p.u=x+1 ∧ p.v=x+1 ∧ a.Perm (x::(x+2)::p.rest)
def topPair (x y : Nat) := (x=p.u ∧ y=p.v) ∨ (x=p.v ∧ y=p.u)
def compatible (a : List Nat) :=
  positive a ∧ a.length=p.parts.length ∧ a.sum=p.parts.sum

theorem gapPos : 0 < p.gap :=
  posProd (fun x hx => p.pos x (by simp [hx]))

theorem maxPart {x : Nat} (h : x ∈ p.parts) : x ≤ p.u := by
  simp only [parts,List.mem_cons] at h
  rcases h with rfl|rfl|h
  · exact Nat.le_refl _
  · exact p.top
  · exact Nat.le_trans (p.other x h) p.top

theorem firstPair {x y : Nat} {r : List Nat} (perm : (x::y::r).Perm p.parts)
    (lt : y ≤ x) :
    x*y ≤ p.u*p.v ∧ (x*y = p.u*p.v → x=p.u ∧ y=p.v) := by
  have xu := p.maxPart (perm.subset (show x ∈ x::y::r by simp))
  have yp := p.pos _ (perm.subset (show y ∈ x::y::r by simp))
  have up := p.pos p.u (by simp)
  have yv : y ≤ p.v := by
    by_cases eq : x=p.u
    · subst x
      have m : y ∈ p.v::p.rest := perm.cons_inv.subset (show y ∈ y::r by simp)
      rcases List.mem_cons.mp m with e|e
      · omega
      · exact p.other y e
    · have h := p.bal p.u (by simp) p.v (by simp)
      omega
  refine ⟨Nat.mul_le_mul xu yv,?_⟩
  intro e
  have a := Nat.mul_le_mul_right y xu
  have b := Nat.mul_le_mul_left p.u yv
  have j : x*y = p.u*y := by omega
  have k : p.u*y = p.u*p.v := by omega
  exact ⟨Nat.mul_right_cancel yp j,Nat.mul_left_cancel up k⟩

theorem minLoss {x y : Nat} {r : List Nat} (perm : (x::y::r).Perm p.parts) :
    p.gap ≤ r.prod ∧ (r.prod=p.gap ↔ p.topPair x y) := by
  have pair : x*y ≤ p.u*p.v ∧ (x*y=p.u*p.v → p.topPair x y) := by
    by_cases l : y ≤ x
    · obtain ⟨a,b⟩ := p.firstPair perm l
      exact ⟨a,fun h => Or.inl (b h)⟩
    · obtain ⟨a,b⟩ := p.firstPair ((List.Perm.swap x y r).trans perm) (by omega)
      rw [Nat.mul_comm x y]
      exact ⟨a,fun h => Or.inr ⟨(b h).2,(b h).1⟩⟩
  have id : x*y*r.prod = p.u*p.v*p.gap := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact permProd perm
  have up := Nat.mul_pos (p.pos p.u (by simp)) (p.pos p.v (by simp))
  constructor
  · apply Nat.le_of_mul_le_mul_left _ up
    rw [← id]
    exact Nat.mul_le_mul_right _ pair.1
  · constructor
    · intro hr
      rw [hr] at id
      exact pair.2 (Nat.mul_right_cancel p.gapPos id)
    · intro hp
      have xx : x*y=p.u*p.v := by
        rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        · exact Nat.mul_comm _ _
      rw [xx] at id
      exact Nat.mul_left_cancel up id

theorem nextValue {a : List Nat} (tie : p.nextSizes a) :
    a.prod + p.gap = p.best := by
  obtain ⟨x,h1,h2,h⟩ := tie
  rw [permProd h]
  unfold best parts gap
  rw [h1,h2]
  simpa only [List.prod_cons,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
    (gain x 0 p.rest.prod).symm

theorem gapInduction (budget : Nat) (a : List Nat) (en : energy a ≤ budget)
    (comp : p.compatible a) (un : ¬a.Perm p.parts) :
    a.prod+p.gap ≤ p.best ∧ (a.prod+p.gap=p.best → p.nextSizes a) := by
  induction budget generalizing a with
  | zero =>
    have no : ¬balanced a := fun ba => un (balancedUnique ba p.bal comp.2.1 comp.2.2)
    obtain ⟨x,d,r,h⟩ := extractPair no
    have e := permSum (h.map (fun x => x*x))
    change energy a = energy _ at e
    have j := decrease x d r
    omega
  | succ N ih =>
    have no : ¬balanced a := fun ba => un (balancedUnique ba p.bal comp.2.1 comp.2.2)
    obtain ⟨x,d,r,h⟩ := extractPair no
    let b := (x+1)::(x+d+1)::r
    have rp : positive r := fun y hy => comp.1 y (h.symm.subset (by simp [hy]))
    have cb : p.compatible b := by
      refine ⟨?_,?_,?_⟩
      · intro y hy
        simp only [b,List.mem_cons] at hy
        rcases hy with rfl|rfl|he
        · omega
        · omega
        · exact rp y he
      · exact h.length_eq.symm.trans comp.2.1
      · have hs := (permSum h).symm.trans comp.2.2
        simp only [b,List.sum_cons] at hs ⊢
        omega
    have pg : b.prod = a.prod + (d+1)*r.prod := by
      rw [permProd h]
      exact gain x d r.prod
    have gr : 0 < r.prod := posProd rp
    have g : (d+1)*r.prod = d*r.prod + r.prod := Nat.succ_mul _ _
    by_cases bp : b.Perm p.parts
    · have bval : b.prod=p.best := permProd bp
      obtain ⟨t,u⟩ := p.minLoss bp
      refine ⟨by omega,?_⟩
      intro eq
      have rep : r.prod=p.gap := by omega
      have zero : d=0 := by
        by_cases dz : d=0
        · exact dz
        · have m := Nat.mul_pos (show 0<d by omega) gr
          omega
      subst d
      have q := u.mp rep
      have v : p.u=x+1 ∧ p.v=x+1 := by unfold topPair at q; omega
      have rem : r.Perm p.rest := by
        unfold parts at bp
        rw [v.1,v.2] at bp
        exact bp.cons_inv.cons_inv
      exact ⟨x,v.1,v.2,h.trans ((rem.cons (x+2)).cons x)⟩
    · have e := permSum (h.map (fun x => x*x))
      change energy a = energy _ at e
      have j : energy b < energy (x::(x+d+2)::r) := decrease x d r
      have smaller := (ih b (by omega) cb bp).1
      exact ⟨by omega,fun _ => by omega⟩

/-- The exact optimum and the gap for every positive tuple of the prescribed sum. -/
theorem twoValues {a : List Nat} (comp : p.compatible a) :
    a.prod ≤ p.best ∧
    (a.prod=p.best ↔ a.Perm p.parts) ∧
    (¬a.Perm p.parts → a.prod+p.gap ≤ p.best) ∧
    (a.prod+p.gap=p.best ↔ p.nextSizes a) := by
  have gp := p.gapPos
  by_cases same : a.Perm p.parts
  · have eq : a.prod=p.best := permProd same
    exact ⟨by omega,⟨fun _ => same,fun _ => eq⟩,fun h => False.elim (h same),
      ⟨fun _ => by omega,fun h => p.nextValue h⟩⟩
  · obtain ⟨b,t⟩ := p.gapInduction _ a (Nat.le_refl _) comp same
    exact ⟨by omega,⟨fun _ => by omega,fun h => False.elim (same h)⟩,fun _ => b,
      ⟨t,fun h => p.nextValue h⟩⟩

/-- An edge between different classes x and y costs the product of untouched sizes. -/
theorem oneLoss {a : List Nat} {x y : Nat} {r : List Nat} (comp : p.compatible a)
    (h : a.Perm (x::y::r)) {m : Nat} (eq : m+r.prod = a.prod) :
    m+p.gap ≤ p.best ∧ (m+p.gap=p.best ↔ a.Perm p.parts ∧ p.topPair x y) := by
  by_cases same : a.Perm p.parts
  · obtain ⟨b,t⟩ := p.minLoss (h.symm.trans same)
    have e : a.prod=p.best := permProd same
    exact ⟨by omega,⟨fun _ => ⟨same,t.mp (by omega)⟩,fun ht => by
      have eqr := t.mpr ht.2
      omega⟩⟩
  · have z := (p.twoValues comp).2.2.1 same
    have g : 0 < r.prod := posProd (fun u hu => comp.1 u (h.symm.subset (by simp [hu])))
    exact ⟨by omega,⟨fun _ => by omega,fun ht => False.elim (same ht.1)⟩⟩
end Profile
end Even
