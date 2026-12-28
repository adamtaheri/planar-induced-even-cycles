import Census
import Balance

/- Finite comparisons. These separate the asymptotic input from the exact
   classification. No bound on the number of induced cycles is a hypothesis. -/
namespace Even
open Classical
noncomputable section
namespace Core
def spare (G : Core) (x : Nat) := x ∉ G.U ∧ G.label x ∉ G.U
def remCount (G : Core) (V : List Nat) := (pick V G.spare).length
def error (G : Core) (E S : List Edge) (d : Nat) :=
  2^G.U.length * E.length^(G.U.length-d) * S.length^d

variable {G : Core} {V : List Nat} {E S : List Edge}
theorem spareZero : G.remCount V = 0 ↔ G.plain V := by
  constructor
  · intro h x hx nu
    by_cases a : G.label x ∈ G.U
    · exact a
    · have hs : x ∈ pick V G.spare := memPick.mpr ⟨hx,nu,a⟩
      rw [List.length_eq_zero_iff.mp h] at hs
      simp at hs
  · intro p
    by_cases z : 0 < G.remCount V
    · obtain ⟨x,h,nu,nl⟩ := memberPick z
      exact False.elim (nl (p x h nu))
    · omega

theorem classCount (G : Core) (V : List Nat) :
    (G.sizes V).sum = (pick V G.classed).length := by
  have a : (G.sizes V).sum = total G.U (fun i => total V (fun y => one (G.inClass i y))) := by
    change total G.U (fun i => (G.cell V i).length) = _
    apply totalEq
    exact fun i _ => (totalPick _ _).symm
  rw [a,totalFlip G.U V (fun i y => one (G.inClass i y)),←totalPick]
  apply totalEq
  intro x _
  by_cases cl : G.classed x
  · have e : ∀ i ∈ G.U, one (G.inClass i x) = one (i=G.label x) := by
      intro i _
      simp [inClass,one,cl.1,eq_comm]
    rw [totalEq e,oneHit G.nd cl.2]
    simp [one,cl]
  · have e : ∀ i ∈ G.U, one (G.inClass i x) = 0 := by
      intro i hi
      have z : ¬G.inClass i x := fun j => cl ⟨j.1,j.2.symm ▸ hi⟩
      simp [one,z]
    rw [totalEq e,totalConst]
    simp [one,cl]

theorem accounting (d : V.Nodup) (sub : G.U ⊆ V) :
    G.U.length + (G.sizes V).sum + G.remCount V = V.length := by
  have hubs : (pick V (fun x => x∈G.U)).Perm G.U := by
    apply (List.perm_ext_iff_of_nodup (ndPick _ d) G.nd).mpr
    intro x
    exact ⟨fun h => (memPick.mp h).2,fun h => memPick.mpr ⟨sub h,h⟩⟩
  have h : ∀ x ∈ V, one (x ∈ G.U) + one (G.classed x) + one (G.spare x) = 1 := by
    intro x _
    by_cases a : x∈G.U <;> by_cases b : G.label x ∈ G.U <;> simp [one,classed,spare,a,b]
  have q := totalEq h
  simp only [totalAdd,totalPick,totalConst,hubs.length_eq,Nat.one_mul] at q
  rw [classCount,remCount]
  exact q

/-- Explicit numerical sufficient conditions at a near-ring. All are eventual
consequences of balanced asymptotic class sizes and linear edge bounds. -/
structure Near (G : Core) (V : List Nat) (E S : List Edge) (p : Profile) (m : Nat) : Prop where
  len : p.parts.length=G.U.length
  sum : p.parts.sum+G.U.length=V.length
  floorPos : 0<m
  floor : ∀ x ∈ G.sizes V, m≤x
  spare : 0<G.remCount V →
    G.error E S 2 + p.gap < G.remCount V * m^(G.U.length-1)
  hub : G.remCount V=0 → G.error E S 3 + p.gap < p.best
  two : G.remCount V=0 →
    G.error E S 3 + p.gap + V.length^(G.U.length-3) < 2 * m^(G.U.length-2)

theorem sized (G : Core) (V : List Nat) : (G.sizes V).length = G.U.length :=
  List.length_map _

variable {p : Profile} {m : Nat}
theorem Near.compat (near : G.Near V E S p m) (d : V.Nodup) (s : G.U ⊆ V)
    (pl : G.plain V) : p.compatible (G.sizes V) := by
  have z := spareZero.mpr pl
  have h := accounting d s
  have ps := near.sum
  exact ⟨fun x hx => Nat.lt_of_lt_of_le near.floorPos (near.floor x hx),
    (G.sized V).trans near.len.symm,by omega⟩

theorem Near.reallocate (near : G.Near V E S p m) (d : V.Nodup) (s : G.U ⊆ V) :
    (G.sizes V).prod + G.remCount V*m^(G.U.length-1) ≤ p.best := by
  have l := G.sized V
  have size := G.size
  have h := accounting d s
  have ps := near.sum
  have pl := near.len
  have floor := near.floor
  cases z : G.sizes V with
  | nil => rw [z] at l; simp at l; omega
  | cons x xs =>
    rw [z,List.length_cons] at l
    rw [z,List.sum_cons] at h
    rw [z] at floor
    have comp : p.compatible ((x+G.remCount V)::xs) := by
      refine ⟨?_,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with e|e
        · have a := floor x (by simp)
          have b := near.floorPos
          omega
        · exact Nat.lt_of_lt_of_le near.floorPos (floor _ (by simp [e]))
      · rw [List.length_cons]; omega
      · rw [List.sum_cons]; omega
    have j := (p.twoValues comp).1
    rw [List.prod_cons,Nat.add_mul] at j
    have g : m^xs.length ≤ xs.prod :=
      prodFloor (fun y hy => floor y (by simp [hy]))
    rw [List.prod_cons,show G.U.length-1=xs.length by omega]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _) j

theorem otherEdge {a b : Nat} (no : ¬G.limited V a b) :
    ∃ c ∈ V, ∃ d ∈ V, G.cross c d ∧ c≠a ∧ c≠b := by
  by_cases e : ∃ c ∈ V, ∃ d ∈ V, G.cross c d ∧ c≠a ∧ c≠b
  · exact e
  exfalso
  apply no
  intro x hx y hy j
  have h1 : x=a ∨ x=b := by
    by_cases h : x=a
    · exact Or.inl h
    have f : x=b := by
      by_cases f : x=b
      · exact f
      · exact False.elim (e ⟨x,hx,y,hy,j,h,f⟩)
    exact Or.inr f
  have h2 : y=a ∨ y=b := by
    have r : G.cross y x := ⟨j.2.1,j.1,G.sym j.2.2.1,Ne.symm j.2.2.2⟩
    by_cases h : y=a
    · exact Or.inl h
    by_cases f : y=b
    · exact Or.inr f
    · exact False.elim (e ⟨y,hy,x,hx,r,h,f⟩)
  have ne : x≠y := fun eq => G.ir (eq ▸ j.2.2.1)
  omega

namespace Census
variable {F : List (List Nat)} (cat : G.Census V F)
include cat

theorem gate (near : G.Near V E S p m) (pools : G.Pools E S)
    (qual : p.best ≤ F.length+p.gap) :
    G.plain V ∧ G.independent ∧ (G.noCross V ∨ ∃ a b, G.sole V a b) := by
  have h := splitCatalog G F
  have a := cat.mainBound
  have plain : G.plain V := by
    apply spareZero.mp
    by_cases j : 0<G.remCount V
    · have gain := near.reallocate cat.vertices cat.hubs
      have cost := near.spare j
      have small : (G.rest F).length ≤ G.error E S 2 := cat.boundAll pools
      omega
    · omega
  have z := spareZero.mpr plain
  have small : (G.rest F).length ≤ G.error E S 3 := cat.boundNone pools plain
  have I : G.independent := by
    by_cases no : G.independent
    · exact no
    · have kill := cat.hubKill no
      have u := near.hub z
      omega
  refine ⟨plain,I,?_⟩
  by_cases there : ∃ a ∈ V, ∃ b ∈ V, G.cross a b
  · obtain ⟨x,hx,y,hy,e⟩ := there
    by_cases one : G.limited V x y
    · exact Or.inr ⟨x,y,hx,hy,e,one⟩
    obtain ⟨u,hu,v,hv,f,ne,ne'⟩ := otherEdge one
    have j1 := pairLower cat.vertices hx hy e near.floor
    have j2 := pairLower cat.vertices hu hv f near.floor
    have overlap := cat.forkBound I e f hx hy hu ne ne'
    have b := (p.twoValues (near.compat cat.vertices cat.hubs plain)).1
    have two := near.two z
    omega
  · exact Or.inl (fun x hx y hy e => there ⟨x,hx,y,hy,e⟩)
end Census
end Core
end
end Even
