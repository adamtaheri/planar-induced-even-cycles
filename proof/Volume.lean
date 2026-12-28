import Clusters
namespace Even.Host
open Classical
noncomputable section


/- The volume is the number of ordered adjacent pairs of distinct
   branches. Contracting adjacent S,T loses two plus twice their codegree. -/
def near (H : Host) (S T : Bag) := S≠T ∧ H.touches S T
def around (H : Host) (L : List Bag) (S : Bag) := pick L (H.near S)
def weightIn (H : Host) (L : List Bag) (S : Bag) := total L (fun T => one (H.near S T))
def volume (H : Host) (L : List Bag) := total L (H.weightIn L)
def co (H : Host) (L : List Bag) (S T : Bag) := H.weightIn (H.around L S) T

variable {H : Host} {S T U : Bag} {L M : List Bag}

theorem near.rev (a : H.near S T) : H.near T S := ⟨Ne.symm a.1,a.2.rev⟩

theorem weightAround : H.weightIn L S = (H.around L S).length := totalPick _ _

theorem weightCons : H.weightIn (S::L) T = one (H.near T S)+H.weightIn L T := rfl

theorem volumeCons : H.volume (S::L)=2*H.weightIn L S+H.volume L := by
  have e : H.weightIn (S::L) S=H.weightIn L S := by
    rw [weightCons]
    simp [one,near]
  have q : total L (H.weightIn (S::L)) =
      total L (fun T => one (H.near S T)+H.weightIn L T) := by
    apply totalEq
    intro T _
    rw [weightCons,show H.near T S = H.near S T from propext ⟨near.rev,near.rev⟩]
  unfold volume
  rw [totalCons,e,q,totalAdd]
  change H.weightIn L S + (H.weightIn L S+_) = _
  omega

theorem volumePerm (H : Host) (e : L.Perm M) : H.volume L=H.volume M := by
  have a : H.weightIn L=H.weightIn M := funext fun _ => permSum (e.map _)
  unfold volume
  rw [a]
  exact permSum (e.map _)

theorem coCons (H : Host) (S T U : Bag) (L : List Bag) :
    H.co (U::L) S T = one (H.near S U ∧ H.near T U)+H.co L S T := by
  unfold co around
  by_cases h : H.near S U
  · simp [pick,h,weightCons]
  · simp [pick,h,one]

theorem nearMerge (c : H.cluster (S::T::L)) (h : U∈L) :
    H.near (merge S T) U ↔ H.near S U ∨ H.near T U := by
  have a := c.sep (List.mem_cons_of_mem _ h)
  have b := c.tail.sep h
  have u := c.tail.tail.ok _ h
  have sa := (a.rev.ne u).symm
  have sb := (b.rev.ne u).symm
  have sm : merge S T≠U := by
    intro e
    obtain ⟨x,hx⟩ := u.live
    have j : merge S T x := e.symm ▸ hx
    exact Or.elim j (fun p => a x p hx) (fun p => b x p hx)
  simp [near,sm,sa,sb,touches.mergeLeft]

theorem contractCost (c : H.cluster (S::T::L)) :
    H.weightIn L (merge S T)+H.co L S T = H.weightIn L S + H.weightIn L T := by
  induction L with
  | nil => rfl
  | cons U L ih =>
    have v : H.cluster (S::T::L) := by
      have p := c.apart
      simp only [List.pairwise_cons,List.forall_mem_cons] at p
      refine ⟨?_,by simp only [List.pairwise_cons,List.forall_mem_cons]; exact
        ⟨⟨p.1.1,p.1.2.2⟩,⟨p.2.1.2,p.2.2.2⟩⟩⟩
      intro x h
      exact c.ok _ (by simp only [List.mem_cons] at h ⊢; grind)
    have g := ih v
    have h : one (H.near (merge S T) U)+one (H.near S U ∧ H.near T U) =
        one (H.near S U)+one (H.near T U) := by
      rw [nearMerge c (List.mem_cons_self ..)]
      by_cases a : H.near S U <;> by_cases b : H.near T U <;> simp [a,b,one]
    rw [coCons,weightCons,weightCons,weightCons]
    omega

theorem volumeContract (c : H.cluster (S::T::L)) (e : H.near S T) :
    H.volume (S::T::L) = H.volume (merge S T::L)+2+2*H.co L S T := by
  have g := contractCost c
  rw [volumeCons,volumeCons,volumeCons,weightCons,show one (H.near S T)=1 by simp [one,e]]
  omega

theorem coPerm (S T : Bag) (H : Host) (e : L.Perm M) : H.co L S T=H.co M S T := by
  unfold co weightIn around pick
  exact permSum ((e.filter _).map _)

theorem coTail (H : Host) (L : List Bag) (S T : Bag) :
    H.co (S::T::L) S T = H.co L S T := by
  rw [coCons,coCons]
  simp [one,near]

theorem findPair (p : 0<H.volume L) :
    ∃ S∈L, ∃ T∈L, H.near S T := by
  by_cases e : ∃ S∈L, ∃ T∈L, H.near S T
  · exact e
  have j : ∀ S∈L, H.weightIn L S ≤ 0 := by
    intro S h
    rw [weightAround]
    by_cases b : 0 < (H.around L S).length
    · exact False.elim (e ⟨S,h,memberPick b⟩)
    · omega
  have z := totalMono (g:=fun _ => 0) j
  rw [totalConst,Nat.zero_mul] at z
  exact False.elim ((Nat.not_le.mpr p) z)
end
end Even.Host
