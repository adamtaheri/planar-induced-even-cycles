import Localization

/- With no leftover vertices, one cross edge can never create a new induced
   even cycle. Hub edges are permitted. We prove this by parity of graph cuts. -/
namespace Even.Core
open Classical
noncomputable section
variable {G : Core} {C : List Nat}
theorem intoCons (G : Core) (a : Nat) (S : List Nat) (x : Nat) :
    G.into (a::S) x = one (G.adj x a) + G.into S x := by
  unfold into
  rw [← totalPick,← totalPick,totalCons]

theorem handshake (G : Core) (S : List Nat) : ∃ h, total S (G.into S) = 2*h := by
  induction S with
  | nil => exact ⟨0,rfl⟩
  | cons a S ih =>
    obtain ⟨h,hh⟩ := ih
    have j : total S (fun x => one (G.adj x a)) = G.into S a := by
      unfold into
      rw [← totalPick]
      apply totalEq
      intro x _
      rw [propext (show G.adj x a ↔ G.adj a x from ⟨G.sym,G.sym⟩)]
    refine ⟨h + G.into S a,?_⟩
    have hfun : G.into (a::S) = fun x => one (G.adj x a) + G.into S x := funext (G.intoCons a S)
    rw [totalCons,intoCons,hfun,totalAdd,hh,j]
    have hz : one (G.adj a a) = 0 := by simp [one,G.ir]
    omega

theorem oneHit {S : List Nat} (nd : S.Nodup) {x : Nat} (h : x ∈ S) :
    total S (fun y => one (y=x)) = 1 := by
  rw [totalPick]
  have p : (pick S (fun y => y=x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (ndPick _ nd) (by simp)).mpr
    intro a
    simp only [memPick,List.mem_singleton]
    exact ⟨fun j => j.2,fun e => ⟨e.symm ▸ h,e⟩⟩
  exact p.length_eq

/-- Every cross edge used by the cycle has endpoints a,b, in either order.
The two given vertices need not themselves lie in the cycle. -/
def limited (G : Core) (C : List Nat) (a b : Nat) :=
  ∀ x ∈ C, ∀ y ∈ C, G.cross x y → (x=a ∧ y=b) ∨ (x=b ∧ y=a)

namespace Cycle
variable (c : G.Cycle C)
include c

theorem noBridge (p : Nat → Prop) {x y : Nat} (hx : x ∈ C) (px : p x)
    (hy : y ∈ C) (ny : ¬p y) (xy : G.adj x y)
    (only : ∀ a ∈ C, p a → ∀ b ∈ C, ¬p b → G.adj a b → a=x ∧ b=y) :
    False := by
  let S := pick C p
  have xs : x ∈ S := memPick.mpr ⟨hx,px⟩
  have sd : S.Nodup := ndPick _ c.nd
  have eq : ∀ a ∈ S, G.into S a + one (a=x) = G.into C a := by
    intro a ha
    obtain ⟨ac,ap⟩ := memPick.mp ha
    by_cases z : a=x
    · subst a
      have nd : (y::S).Nodup :=
        List.nodup_cons.mpr ⟨fun he => ny (memPick.mp he).2,sd⟩
      have m : (pick (y::S) (G.adj x)).Perm (pick C (G.adj x)) := by
        apply (List.perm_ext_iff_of_nodup (ndPick _ nd) (ndPick _ c.nd)).mpr
        intro b
        simp only [memPick,List.mem_cons]
        constructor
        · rintro ⟨rfl|j,e⟩
          · exact ⟨hy,e⟩
          · exact ⟨(memPick.mp j).1,e⟩
        · rintro ⟨bc,e⟩
          by_cases bh : p b
          · exact ⟨Or.inr (memPick.mpr ⟨bc,bh⟩),e⟩
          · exact ⟨Or.inl (only x hx px b bc bh e).2,e⟩
      have he : G.into (y::S) x = G.into C x := m.length_eq
      rw [intoCons] at he
      simp [one,xy] at he ⊢
      omega
    · have m : (pick S (G.adj a)).Perm (pick C (G.adj a)) := by
        apply (List.perm_ext_iff_of_nodup (ndPick _ sd) (ndPick _ c.nd)).mpr
        intro b
        simp only [memPick]
        constructor
        · exact fun h => ⟨(memPick.mp h.1).1,h.2⟩
        · rintro ⟨bc,e⟩
          by_cases bh : p b
          · exact ⟨memPick.mpr ⟨bc,bh⟩,e⟩
          · exact False.elim (z (only a ac ap b bc bh e).1)
      simp only [one,z,↓reduceIte,Nat.add_zero]
      exact m.length_eq
  have e1 := totalEq eq
  rw [totalAdd,oneHit sd xs] at e1
  have e2 : total S (G.into C) = 2 * S.length := by
    rw [← totalConst]
    exact totalEq (fun a ha => c.degree a (memPick.mp ha).1)
  obtain ⟨h,e3⟩ := handshake G S
  omega

theorem touches {a b : Nat} (cl : G.plain C) (mix : G.mixed C)
    (lim : G.limited C a b) {x : Nat} (hx : x ∈ C) (xu : x ∉ G.U) :
    ∃ u ∈ C, u ∈ G.U ∧ G.adj x u := by
  by_cases h : ∃ u ∈ C, u ∈ G.U ∧ G.adj x u
  · exact h
  exfalso
  let P := G.inClass (G.label x)
  have px : P x := ⟨xu,rfl⟩
  have cx : G.classed x := ⟨xu,cl x hx xu⟩
  have force : ∀ u ∈ C, P u → ∀ v ∈ C, ¬P v → G.adj u v → G.cross u v := by
    intro u uc up v vc vn e
    have cu : G.classed u := ⟨up.1,cl u uc up.1⟩
    have vu : v ∉ G.U := fun vh =>
      h ⟨v,vc,vh,sameHub cu xu up.2.symm vh e⟩
    exact ⟨cu,⟨vu,cl v vc vu⟩,e,fun he => vn ⟨vu,he.symm.trans up.2⟩⟩
  obtain ⟨u,uc,up,v,vc,vn,e⟩ := c.cut P ⟨x,hx,px⟩ (mix _ cx.2)
  apply c.noBridge P uc up vc vn e
  intro i ic ip j jc jn ij
  rcases lim u uc v vc (force u uc up v vc vn e) with h1|h1 <;>
    rcases lim i ic j jc (force i ic ip j jc jn ij) with h2|h2
  · exact ⟨h2.1.trans h1.1.symm,h2.2.trans h1.2.symm⟩
  · exact False.elim (vn ((h2.1.trans h1.2.symm) ▸ ip))
  · exact False.elim (vn ((h2.1.trans h1.2.symm) ▸ ip))
  · exact ⟨h2.1.trans h1.1.symm,h2.2.trans h1.2.symm⟩

theorem oneCross {a b : Nat} (cl : G.plain C) (mix : G.mixed C)
    (lim : G.limited C a b) : G.transv C := by
  by_cases nt : G.transv C
  · exact nt
  exfalso
  have sub : pick C (fun x => x ∉ G.U) ⊆ a::b::G.reg C := by
    intro x hx
    obtain ⟨xc,xu⟩ := memPick.mp hx
    by_cases o : G.ordinary C x
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (memPick.mpr ⟨xc,o⟩))
    obtain ⟨u,uc,uu,e⟩ := c.touches cl mix lim xc xu
    have cx : G.classed x := ⟨xu,cl x xc xu⟩
    obtain ⟨y,yc,yu,xy,dy⟩ := c.exitClass xc cx o uc uu e
    rcases lim x xc y yc ⟨cx,⟨yu,cl y yc yu⟩,xy,Ne.symm dy⟩ with j|j
    · exact List.mem_cons.mpr (Or.inl j.1)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl j.1)))
  have z := (ndPick _ c.nd).length_le_of_subset sub
  simp only [List.length_cons] at z
  have l := c.len
  have t := c.q3 nt cl
  have h := complement C (fun x => x ∈ G.U)
  have bnd := c.sBound
  unfold hubs at bnd
  omega
end Cycle
end
end Even.Core
