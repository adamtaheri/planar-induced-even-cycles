import Pins

/- From vertex-set cycles to the exact number of clean rows, and inclusion-exclusion
   for potentially overlapping cross-edge losses. -/
namespace Even
open Classical
noncomputable section

theorem inclusion {α : Type} (s : List α) (p q r t : α → Prop)
    (ex : ∀ x ∈ s, p x → ¬q x ∧ ¬r x) (both : ∀ x ∈ s, q x → r x → t x) :
    (pick s p).length + (pick s q).length + (pick s r).length ≤
      s.length + (pick s t).length := by
  have j : ∀ x ∈ s, one (p x) + one (q x) + one (r x) ≤ 1 + one (t x) := by
    intro x hx
    have a := ex x hx
    have b := both x hx
    unfold one
    split <;> split <;> split <;> split <;> grind
  have b := totalMono j
  simp only [totalAdd,totalPick,totalConst,Nat.one_mul] at b
  exact b

namespace Core
/-- A catalogue contains exactly one list for each vertex set that induces a cycle.
The vertices are encoded by natural numbers. The order on each list is immaterial. -/
structure Census (G : Core) (V : List Nat) (F : List (List Nat)) : Prop where
  vertices : V.Nodup
  hubs : G.U ⊆ V
  tour : G.Tour
  nd : distinctSets F
  sound : ∀ C ∈ F, C ⊆ V ∧ G.Cycle C
  complete : ∀ C, C ⊆ V → G.Cycle C → ∃ D ∈ F, supp C=supp D
  mixed : ∀ C ∈ F, G.mixed C

def sole (G : Core) (V : List Nat) (a b : Nat) :=
  a ∈ V ∧ b ∈ V ∧ G.cross a b ∧ G.limited V a b
def main (G : Core) (F : List (List Nat)) := pick F G.transv
def rest (G : Core) (F : List (List Nat)) := pick F (fun C => ¬G.transv C)
variable {G : Core} {V C : List Nat} {F : List (List Nat)}

theorem subCatalog {P : List Nat → Prop} (d : distinctSets F) : distinctSets (pick F P) := by
  unfold distinctSets List.Nodup at *
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp d).filter _

theorem splitCatalog (G : Core) (F : List (List Nat)) :
    (G.main F).length + (G.rest F).length = F.length := complement F G.transv

theorem limitedSub {a b : Nat} (h : G.limited V a b) (s : C ⊆ V) :
    G.limited C a b := fun _ hx _ hy => h _ (s hx) _ (s hy)

theorem plainSub (p : G.plain V) (s : C ⊆ V) : G.plain C :=
  fun _ hx => p _ (s hx)

theorem rowSetNo {X : List Nat} (_r : X ∈ G.rows V) (cl : G.clean X)
    {a b : Nat} (e : G.cross a b) : ¬([a,b] ⊆ X) := by
  intro s
  exact cl a (s (by simp)) b (s (by simp)) e.2.2.1

namespace Census
variable (cat : G.Census V F)
include cat

theorem mainBound : (G.main F).length ≤ (G.sizes V).prod := by
  have sub : (G.main F).map supp ⊆ G.rowSets V := by
    intro p hp
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨cf,t⟩ := memPick.mp hc
    obtain ⟨s,c⟩ := cat.sound C cf
    obtain ⟨X,r,e⟩ := c.rowOf s t
    exact List.mem_map.mpr ⟨X,r,e.symm⟩
  have a := List.Nodup.length_le_of_subset (subCatalog cat.nd) sub
  rw [List.length_map,rowSetsLen] at a
  exact a

theorem hubKill (h : ¬G.independent) : (G.main F).length = 0 := by
  by_cases b : 0 < (G.main F).length
  · obtain ⟨C,cf,t⟩ := memberPick b
    exact False.elim (h ((cat.sound C cf).2.noHubEdge t))
  · omega

theorem bijection (I : G.independent) :
    (G.main F).length = (pick (G.rows V) G.clean).length := by
  have nd1 : ((G.main F).map supp).Nodup := subCatalog cat.nd
  have nd2 : ((pick (G.rows V) G.clean).map G.rowSet).Nodup :=
    ndMap (ndPick _ (G.rowsNd cat.vertices))
      fun _ h _ k => rowUnique (memPick.mp h).1 (memPick.mp k).1
  have pe : ((G.main F).map supp).Perm ((pick (G.rows V) G.clean).map G.rowSet) := by
    apply (List.perm_ext_iff_of_nodup nd1 nd2).mpr
    intro p
    constructor
    · intro hp
      obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hp
      obtain ⟨cf,t⟩ := memPick.mp hc
      obtain ⟨s,c⟩ := cat.sound C cf
      obtain ⟨X,r,e⟩ := c.rowOf s t
      have sub : X ⊆ C := by
        intro x hx
        have z : G.rowSet X x := List.mem_append_right _ hx
        rw [← e] at z
        exact z
      have cl : G.clean X := fun _ hx _ hy h =>
        c.noSelectedCross t (sub hx) (sub hy) (crossInRow r hx hy h)
      exact List.mem_map.mpr ⟨X,memPick.mpr ⟨r,cl⟩,e.symm⟩
    · intro hp
      obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨r,cl⟩ := memPick.mp hx
      have sub : G.U++X ⊆ V := by
        intro u hu
        rcases List.mem_append.mp hu with h|h
        · exact cat.hubs h
        · exact ((rowShape r).2 _ h).1
      obtain ⟨D,hd,e⟩ := cat.complete _ sub (rowCycle cat.tour I r cl)
      exact List.mem_map.mpr ⟨D,memPick.mpr ⟨hd,trTransfer (rowTrans r) e⟩,e.symm⟩
  simpa only [List.length_map] using pe.length_eq

theorem boundAll {E S : List Edge} (pools : G.Pools E S) :
    (G.rest F).length ≤ 2^G.U.length * E.length^(G.U.length-2) * S.length^2 := by
  apply bound2 (subCatalog cat.nd) pools
  intro C hc
  obtain ⟨cf,t⟩ := memPick.mp hc
  exact ⟨(cat.sound C cf).2,cat.mixed C cf,t⟩

theorem boundNone {E S : List Edge} (pools : G.Pools E S) (p : G.plain V) :
    (G.rest F).length ≤ 2^G.U.length * E.length^(G.U.length-3) * S.length^3 := by
  apply bound3 (subCatalog cat.nd) pools
  intro C hc
  obtain ⟨cf,t⟩ := memPick.mp hc
  exact ⟨(cat.sound C cf).2,cat.mixed C cf,t,plainSub p (cat.sound C cf).1⟩

theorem limitedCount {a b : Nat} (p : G.plain V) (lim : G.limited V a b) :
    (G.main F).length = F.length := by
  have eq : G.main F = F := by
    apply List.filter_eq_self.mpr
    intro C hc
    obtain ⟨s,c⟩ := cat.sound C hc
    exact decide_eq_true (c.oneCross (plainSub p s) (cat.mixed C hc) (limitedSub lim s))
  rw [eq]

theorem noCrossCount (p : G.plain V) (I : G.independent) (n : G.noCross V) :
    F.length = (G.sizes V).prod := by
  have lim : G.limited V 0 0 := fun _ hx _ hy e => False.elim (n _ hx _ hy e)
  have eq : pick (G.rows V) G.clean = G.rows V := by
    apply List.filter_eq_self.mpr
    exact fun _ r => decide_eq_true (cleanIfNone r n)
  rw [← cat.limitedCount p lim,cat.bijection I,eq,rowsLen]

theorem exactOne {a b : Nat} (p : G.plain V) (I : G.independent) (s : G.sole V a b) :
    F.length + G.loss V [a,b] = (G.sizes V).prod := by
  obtain ⟨_,_,e,lim⟩ := s
  have hp : pick (G.rows V) (fun X => [a,b] ⊆ X) =
      pick (G.rows V) (fun X => ¬G.clean X) := by
    apply List.filter_congr
    intro X r
    have h : [a,b] ⊆ X ↔ ¬G.clean X := by
      constructor
      · exact fun j cl => rowSetNo r cl e j
      · intro n
        by_cases t : a ∈ X ∧ b ∈ X
        · exact fun _ h => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with rfl|rfl
            · exact t.1
            · exact t.2
        · exact False.elim (n (cleanIfOne r lim t))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,h]
  unfold loss
  rw [← cat.limitedCount p lim,cat.bijection I,hp,complement,rowsLen]

theorem forkBound {a b c d : Nat} (I : G.independent)
    (ab : G.cross a b) (cd : G.cross c d)
    (av : a ∈ V) (bv : b ∈ V) (cv : c ∈ V) (ca : c≠a) (cb : c≠b) :
    (G.main F).length + G.loss V [a,b] + G.loss V [c,d] ≤
       (G.sizes V).prod + V.length^(G.U.length-3) := by
  have z := inclusion (G.rows V) G.clean (fun X => [a,b] ⊆ X) (fun X => [c,d] ⊆ X)
    (fun X => [a,b,c] ⊆ X) (fun _ r cl => ⟨rowSetNo r cl ab,rowSetNo r cl cd⟩)
    (by
      intro X _ h j y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · exact h (by simp)
      · exact h (by simp)
      · exact j (by simp))
  have ne : a≠b := fun h => ab.2.2.2 (congrArg G.label h)
  have nd : [a,b,c].Nodup := by simp [ne,Ne.symm ca,Ne.symm cb]
  have pins : ∀ y ∈ [a,b,c], y∈V ∧ G.classed y := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact ⟨av,ab.1⟩
    · exact ⟨bv,ab.2.1⟩
    · exact ⟨cv,cd.1⟩
  have h := (lossUpper cat.vertices pins).resolve_right (fun b => b nd)
  rw [cat.bijection I,← rowsLen]
  exact Nat.le_trans z (Nat.add_le_add_left h _)
end Census
end Core
end
end Even
