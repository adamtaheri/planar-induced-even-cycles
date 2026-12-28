import RemovePair
namespace Even
open Classical
noncomputable section


/- If a cycle has two adjacent low-degree vertices, remove the head of
a bounded-outdegree orientation of their edge and its next neighbor.
The remaining k−1 matching edges determine the cycle up to O_k(n/R)
choices. This treats every nonalternating orientation at the same time. -/
theorem poolWidth {E S m : List Edge} {n : Nat} (h : m ∈ pool E S n 0) :
    m.length=n := by
  induction n generalizing m with
  | zero =>
    have a : m=[] := List.mem_singleton.mp h
    simp [a]
  | succ t ih =>
    rw [pool] at h
    obtain ⟨x,hx,j⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp j
    exact congrArg Nat.succ (ih hl)

def lowCost (k : Nat) := 8*(2*(k-1))*16^(k-1)
namespace Host
variable (H : Host) (R : Nat)
def cheap (C : List Nat) :=
  ∃ x∈C, ∃ y∈C, H.adj x y ∧ x∉H.big R ∧ y∉H.big R

def options (y : Nat) := if R*H.deg y ≤ H.V.length then H.nbr H.V y else []

def restore (f : Nat → List Nat) (m : List Edge) :=
  (ends m).flatMap fun x => (f x).flatMap fun y =>
    (H.options R y).map fun z => supp (ends m++[z,y])

variable {H R} {E : List Edge} {f : Nat → List Nat} {k : Nat} {C : List Nat}

theorem restoreLength (out : H.outLists H.V f) (pos : 0<R)
    (m : List Edge) : (H.restore R f m).length ≤ H.V.length/R*8*(2*m.length) := by
  rw [← endsLen]
  apply flatBound
  intro x _
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (out.1 x))
  apply flatBound
  intro y _
  rw [List.length_map]
  unfold options
  split
  next a => exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact a)
  next => exact Nat.zero_le _

theorem cheapCover (out : H.outLists H.V f)
    (all : ∀ x∈H.V, ∀ y∈H.V, H.adj x y → (x,y)∈E)
    (sub : C⊆H.V) (c : H.cycle k C) (cheap : H.cheap R C) :
    supp C ∈ (pool E [] (k-1) 0).flatMap (H.restore R f) := by
  have choose : ∃ x∈C, ∃ y∈C, H.adj x y ∧ y∉H.big R ∧ y∈f x := by
    obtain ⟨x,xc,y,yc,e,m,n⟩ := cheap
    rcases out.2 x (sub xc) y (sub yc) e with a|a
    · exact ⟨x,xc,y,yc,e,n,a⟩
    · exact ⟨y,yc,x,xc,H.sym e,m,a⟩
  obtain ⟨x,xc,y,yc,e,n,l⟩ := choose
  obtain ⟨z,zc,g,m,len,edges,u,p⟩ := c.removePair xc yc e
  have o : z ∈ H.options R y := by
    have a : R*H.deg y ≤ H.V.length :=
      Nat.le_of_not_lt (fun h => n (memPick.mpr ⟨sub yc,h⟩))
    simp only [options,a,↓reduceIte]
    exact memPick.mpr ⟨sub zc,g⟩
  have t : m∈pool E [] (k-1) 0 := by
    rw [←len]
    apply poolMem (fun _ => False) _ (fun _ _ q => False.elim q) 0 (Nat.zero_le _)
    intro b hb
    have j := edges _ hb
    exact all b.1 (H.closed _ _ j) b.2 (H.closed _ _ (H.sym j)) j
  exact List.mem_flatMap.mpr ⟨m,t,List.mem_flatMap.mpr ⟨x,u,List.mem_flatMap.mpr
    ⟨y,l,List.mem_map.mpr ⟨z,o,funext fun x => propext p.mem_iff.symm⟩⟩⟩⟩

theorem sparse.cheapCount (s : H.sparse) (pos : 0<R) (k : Nat) :
    (pick (H.cycles k) (H.cheap R)).length ≤
      H.V.length/R * lowCost k * H.V.length^(k-1) := by
  obtain ⟨f,out⟩ := s.orient (fun _ h => h) H.nd
  obtain ⟨E,cap,all⟩ := (s H.model rfl).2.2 H.V (fun _ h => h) H.nd
  have all' : ∀ x∈H.V, ∀ y∈H.V, H.adj x y → (x,y)∈E := all
  let M := pool E [] (k-1) 0
  have sub : (pick (H.cycles k) (H.cheap R)).map supp ⊆ M.flatMap (H.restore R f) := by
    intro p hp
    obtain ⟨C,h,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,b⟩ := memPick.mp h
    obtain ⟨v,c⟩ := memPick.mp t
    exact cheapCover out all' (powerSub v) c b
  have d : distinctSets (pick (H.cycles k) (H.cheap R)) :=
    Core.subCatalog (Core.subCatalog (powerSupports H.nd))
  have j := List.Nodup.length_le_of_subset d sub
  rw [List.length_map] at j
  have a : ∀ m∈M, (H.restore R f m).length ≤ H.V.length/R*8*(2*(k-1)) := by
    intro m h
    have l := restoreLength out pos m
    rwa [poolWidth h] at l
  have q : M.length ≤ 16^(k-1)*H.V.length^(k-1) := by
    have l := poolBound E [] (k-1) 0
    simp only [Nat.sub_zero,Nat.pow_zero,Nat.mul_one] at l
    apply Nat.le_trans (Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)))
    rw [Nat.mul_pow,show 16=(2:Nat)*8 by decide,Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (Nat.le_trans j (flatBound a))
  apply Nat.le_trans (Nat.mul_le_mul_left _ q)
  exact Nat.le_of_eq (by unfold lowCost; ac_rfl)

end Host
end
end Even
