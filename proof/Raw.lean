import FiveMinor

/- The inherited stability conclusion only needs raw common-neighbour counts.
   Convert those to the exact-pair classes of the finite theorem. -/
namespace Even.Core
open Classical
noncomputable section

def common (G : Core) (V : List Nat) (i : Nat) :=
  pick V (fun x => G.adj x i ∧ G.adj x (G.nxt i))
def extra (G : Core) (V : List Nat) (i u : Nat) :=
  pick (G.common V i) (fun x => u≠i ∧ u≠G.nxt i ∧ G.adj x u)

variable {G : Core} {V : List Nat} {i u : Nat}

theorem noShortMinor.extraBound (p : G.noShortMinor) (d : V.Nodup) (hi : i∈G.U)
    (u : Nat) : (G.extra V i u).length ≤ 2 := by
  have nd : (G.extra V i u).Nodup := ndPick _ (ndPick _ d)
  have touch : ∀ x y, G.adj x y → G.focuses (x,x) y := by
    intro x y e
    have ne : x≠y := fun h => G.ir (h ▸ e)
    exact ⟨ne,ne,Or.inl e⟩
  have valid : ∀ x ∈ G.extra V i u, u≠i ∧ u≠G.nxt i ∧ G.fork u i (G.nxt i) (x,x) := by
    intro x hx
    obtain ⟨h,nu,nv,e⟩ := memPick.mp hx
    obtain ⟨_,a,b⟩ := memPick.mp h
    exact ⟨nu,nv,Or.inl rfl,touch _ _ e,touch _ _ a,touch _ _ b⟩
  generalize G.extra V i u = s at *
  match s with
  | [] | [_] | [_,_] => simp
  | a::b::c::r =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨j,k,h⟩ := valid a (by simp)
    exact False.elim (p _ _ _ j k (G.move hi).symm _ _ _
      h (valid b (by simp)).2.2 (valid c (by simp)).2.2
      (by simp [apart,nd.1.1]) (by simp [apart,nd.1.2.1])
      (by simp [apart,nd.2.1.1]))

theorem noShortMinor.commonBound (p : G.noShortMinor) (d : V.Nodup) (hi : i∈G.U) :
    (G.common V i).length ≤ (G.cell V i).length + 3*G.U.length := by
  have sub : G.common V i ⊆ (G.cell V i ++ G.U) ++ G.U.flatMap (G.extra V i) := by
    intro x hx
    obtain ⟨xv,e,f⟩ := memPick.mp hx
    by_cases u : x∈G.U
    · exact List.mem_append_left _ (List.mem_append_right _ u)
    by_cases o : ∃ y∈G.U, y≠i ∧ y≠G.nxt i ∧ G.adj x y
    · obtain ⟨y,hy,n,m,j⟩ := o
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,hy,memPick.mpr ⟨hx,n,m,j⟩⟩)
    have tag : G.label x=i := by
      apply (G.exactPair u hi).mpr
      intro y hy
      constructor
      · intro a
        by_cases j : y=i ∨ y=G.nxt i
        · exact j
        · exact False.elim (o ⟨y,hy,by omega,by omega,a⟩)
      · rintro (rfl|rfl)
        · exact e
        · exact f
    exact List.mem_append_left _ (List.mem_append_left _ (memPick.mpr ⟨xv,u,tag⟩))
  have a : (G.common V i).Nodup := ndPick _ d
  have b := a.length_le_of_subset sub
  rw [List.length_append,List.length_append] at b
  have j := flatBound (s:=G.U) (f:=G.extra V i) (fun u _ => p.extraBound d hi u)
  omega

def scale (k : Nat) := 6*(2*constant k)^k
def precision (k : Nat) := 4*k*(scale k+1)+2
def threshold (k : Nat) := precision k*(3*k*k)

/-- For every consecutive pair, its number t of common neighbors satisfies
    t ≥ (1−1/precision(k)) n/k. This is weaker than the full stability input. -/
def raw (G : Core) (V : List Nat) :=
  ∀ i∈G.U, precision G.U.length * V.length ≤
    precision G.U.length * G.U.length * (G.common V i).length + V.length

theorem constantLarge {k : Nat} (h : 3≤k) : 2*k ≤ constant k ∧ 0<constant k := by
  unfold constant
  omega

theorem scaleLarge {k : Nat} (h : 3≤k) : 6 ≤ scale k := by
  have t := Nat.pow_pos (n:=k) (Nat.mul_pos (by decide : 0<2) (constantLarge h).2)
  unfold scale
  omega

theorem cutoffOfRaw {k n m r w : Nat} (k3 : 3≤k)
    (large : threshold k ≤ n) (a : k*m+r+k ≤ n)
    (b : w ≤ m+3*k) (c : precision k*n ≤ precision k*k*w+n) :
    n ≤ 2*k*m ∧ scale k*(r+1)<m ∧ 4*n ≤ 4*k*m+m := by
  let z := n-k*m
  have id : n=k*m+z := by unfold z; omega
  have cap : precision k*k*(3*k) ≤ n := by
    unfold threshold at large
    rw [show precision k*k*(3*k)=precision k*(3*k*k) by ac_rfl]
    exact large
  have q := Nat.mul_le_mul_left (precision k*k) b
  rw [Nat.mul_add] at q
  have expand : precision k*n = precision k*k*m+precision k*z := by
    conv => lhs; rw [id]
    rw [Nat.mul_add,Nat.mul_assoc]
  have l : precision k*z ≤ 2*n := by omega
  have le : 2*(scale k+1)*z ≤ m := by
    unfold precision at l
    rw [Nat.add_mul] at l
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*k by omega)
    rw [show 2*k*(2*(scale k+1)*z)=4*k*(scale k+1)*z by grind]
    rw [Nat.mul_assoc 2 k m]
    omega
  have p := scaleLarge k3
  have upper := Nat.mul_le_mul_right z p
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at le
  have z1 : r+1≤z := by omega
  have z2 := Nat.mul_le_mul_left (scale k) z1
  have m1 := Nat.mul_le_mul_right m (show 1≤k by omega)
  rw [Nat.one_mul] at m1
  rw [Nat.mul_assoc 2 k m,Nat.mul_assoc 4 k m]
  omega

theorem upperProfile {p : Profile} {n k : Nat} (l : p.parts.length=k)
    (s : p.parts.sum+k=n) : k*p.u ≤ n := by
  have lo : ∀ x ∈ p.parts, p.u-1 ≤ x := by
    intro x hx
    have y := p.bal p.u (by simp) x hx
    omega
  have e := sumLower lo
  rw [l,Nat.mul_comm] at e
  have h := p.pos p.u (by simp)
  have q : k*p.u = k*(p.u-1)+k := by
    conv => lhs; rw [show p.u=p.u-1+1 by omega]
    rw [Nat.mul_succ]
  omega

theorem minCell (G : Core) (V : List Nat) :
    ∃ i∈G.U, ∀ x∈G.sizes V, (G.cell V i).length ≤ x := by
  cases h : (G.sizes V).min? with
  | none =>
    have z := List.min?_eq_none_iff.mp h
    have l := G.sized V
    have s := G.size
    rw [z,List.length_nil] at l
    omega
  | some m =>
    obtain ⟨mem,b⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ⟨i,hi,b⟩

theorem closeOfRaw {p : Profile} (d : V.Nodup) (sub : G.U⊆V) (minor : G.noShortMinor)
    (v : G.inGraph V) (edgeBudget : G.edgeBudget V) (l : p.parts.length=G.U.length)
    (s : p.parts.sum+G.U.length=V.length) (large : threshold G.U.length ≤ V.length)
    (r : G.raw V) :
    ∃ m E S, G.Pools E S ∧ G.Close V E S p m (constant G.U.length) ∧ G.filled V := by
  obtain ⟨i,hi,floor⟩ := G.minCell V
  let m := (G.cell V i).length
  have h := sumLower floor
  rw [sized] at h
  have q := accounting d sub
  have lo : G.U.length*m+G.remCount V+G.U.length ≤ V.length := by
    rw [Nat.mul_comm]
    unfold m
    omega
  obtain ⟨nm,cut,ratio⟩ := cutoffOfRaw G.size large lo (minor.commonBound d hi) (r _ hi)
  obtain ⟨E,S,pools,b,c⟩ := minor.pools d v edgeBudget nm
  obtain ⟨big,pos⟩ := constantLarge G.size
  have x : V.length ≤ constant G.U.length*m := Nat.le_trans nm (Nat.mul_le_mul_right _ big)
  have rel : 4*G.U.length*p.u ≤ 4*G.U.length*m + p.u := by
    by_cases j : p.u ≤ m
    · exact Nat.le_trans (Nat.mul_le_mul_left _ j) (Nat.le_add_right _ _)
    · have a := upperProfile l s
      rw [Nat.mul_assoc 4 G.U.length p.u]
      omega
  exact ⟨m,E,S,pools,⟨l,s,floor,pos,x,b,c,rel,cut⟩,filledFrom (m:=m) (by omega) floor⟩
end
end Even.Core
