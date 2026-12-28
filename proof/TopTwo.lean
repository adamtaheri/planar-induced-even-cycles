import Gate

/- The finite top-two theorem. All count conclusions concern unlabelled induced
   vertex sets. Quantitative sparsity and near-balance assumptions are stated in
   Core.Near. Their eventual validity for planar near-extremizers is separate. -/
namespace Even.Core
noncomputable section

def bestCase (G : Core) (V : List Nat) (p : Profile) :=
  G.plain V ∧ G.independent ∧ G.noCross V ∧ (G.sizes V).Perm p.parts

def runnerCase (G : Core) (V : List Nat) (p : Profile) :=
  G.plain V ∧ G.independent ∧
    ((G.noCross V ∧ p.nextSizes (G.sizes V)) ∨
     ((G.sizes V).Perm p.parts ∧ ∃ a b, G.sole V a b ∧
       p.topPair (G.cell V (G.label a)).length (G.cell V (G.label b)).length))

namespace Census
variable {G : Core} {V : List Nat} {E S : List Edge} {F : List (List Nat)}
variable {p : Profile} {m : Nat} (cat : G.Census V F)
include cat

theorem optimumCount (h : G.bestCase V p) : F.length = p.best := by
  obtain ⟨plain,ind,noc,bal⟩ := h
  exact (cat.noCrossCount plain ind noc).trans (permProd bal)

theorem secondCount (h : G.runnerCase V p) : F.length+p.gap = p.best := by
  obtain ⟨plain,ind,h⟩ := h
  rcases h with ⟨no,tie⟩|⟨bal,a,b,s,top⟩
  · rw [cat.noCrossCount plain ind no]
    exact p.nextValue tie
  · obtain ⟨r,pe,eq⟩ := pairLoss cat.vertices s.1 s.2.1 s.2.2.1
    have e1 := cat.exactOne plain ind s
    rw [eq,(p.minLoss (pe.symm.trans bal)).2.mpr top] at e1
    exact e1.trans (permProd bal)

theorem classify (near : G.Near V E S p m) (pools : G.Pools E S) :
    F.length + p.gap < p.best ∨
    (F.length = p.best ∧ G.bestCase V p) ∨
    (F.length + p.gap = p.best ∧ G.runnerCase V p) := by
  by_cases qual : p.best ≤ F.length+p.gap
  · obtain ⟨plain,ind,kind⟩ := cat.gate near pools qual
    have comp := near.compat cat.vertices cat.hubs plain
    rcases kind with no|⟨a,b,s⟩
    · have n := cat.noCrossCount plain ind no
      obtain ⟨_,be,gap,tie⟩ := p.twoValues comp
      by_cases bal : (G.sizes V).Perm p.parts
      · exact Or.inr (Or.inl ⟨n.trans (be.mpr bal),plain,ind,no,bal⟩)
      · have j := gap bal
        exact Or.inr (Or.inr ⟨by omega,plain,ind,Or.inl ⟨no,tie.mp (by omega)⟩⟩)
    · obtain ⟨r,pe,eq⟩ := pairLoss cat.vertices s.1 s.2.1 s.2.2.1
      have j := cat.exactOne plain ind s
      rw [eq] at j
      obtain ⟨g,h⟩ := p.oneLoss comp pe j
      have exactVal := Nat.le_antisymm g qual
      obtain ⟨bal,top⟩ := h.mp exactVal
      exact Or.inr (Or.inr ⟨exactVal,plain,ind,Or.inr ⟨bal,a,b,s,top⟩⟩)
  · exact Or.inl (by omega)

/-- Finite form of both bounds and both classifications. The hypotheses of
Near concern only k, n, the class sizes and the two edge pool lengths. -/
theorem topTwo (near : G.Near V E S p m) (pools : G.Pools E S) :
    F.length ≤ p.best ∧
    (F.length=p.best ↔ G.bestCase V p) ∧
    (¬G.bestCase V p → F.length+p.gap ≤ p.best) ∧
    (F.length+p.gap=p.best ↔ G.runnerCase V p) := by
  have z := cat.classify near pools
  have g := p.gapPos
  refine ⟨?_,⟨?_,cat.optimumCount⟩,?_,⟨?_,cat.secondCount⟩⟩
  · rcases z with h|⟨h,_⟩|⟨h,_⟩ <;> omega
  · intro eq
    rcases z with h|⟨_,b⟩|⟨h,_⟩
    · omega
    · exact b
    · omega
  · intro no
    rcases z with h|⟨_,b⟩|⟨h,_⟩
    · omega
    · exact False.elim (no b)
    · omega
  · intro eq
    rcases z with h|⟨h,_⟩|⟨_,b⟩
    · omega
    · omega
    · exact b
end Census
end
end Even.Core
#print axioms Even.Core.Census.topTwo
