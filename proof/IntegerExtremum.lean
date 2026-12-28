import Thin
namespace Even
open Classical
noncomputable section


/- A balanced integer tuple dominates every edge-weighted cycle count of
at most its total mass. The proof deletes one copy from a heaviest edge
class and pays the exact increment. -/
theorem topSplit {p : List Nat} (bal : balanced p) (pos : 0<p.sum) :
    ∃ b t, p.Perm ((b+1)::t) ∧ balanced t ∧ balanced (b::t) ∧
      t.length*b ≤ t.sum := by
  have ne : ∃x,x∈p := by
    cases p with
    | nil => exact False.elim ((Nat.lt_irrefl 0) pos)
    | cons x _ => exact ⟨x,by simp⟩
  obtain ⟨u,hu,m⟩ := attains ne id
  have upper : ∀ y∈p, y≤u := m
  have up : 0<u := by
    have h := sumUpper upper
    by_cases a : u=0
    · rw [a,Nat.zero_mul] at h
      omega
    · omega
  let t := p.erase u
  have lo : ∀ y∈t, u-1≤y := by
    intro y hy
    have c := bal u hu y (List.mem_of_mem_erase hy)
    omega
  have hi : ∀ y∈t, y≤u := fun _ h => upper _ (List.mem_of_mem_erase h)
  refine ⟨u-1,t,?_,?_,?_,?_⟩
  · rw [show u-1+1=u by omega]
    exact List.perm_cons_erase hu
  · exact fun x hx y hy => bal x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|j <;> rcases List.mem_cons.mp hy with rfl|l
    · omega
    · have h := lo _ l; omega
    · have h := hi _ j; omega
    · have h := lo _ l; have g := hi _ j; omega
  · rw [Nat.mul_comm]
    exact sumLower lo

namespace Net
variable {W : Net} {S F' : List Nat} {k : Nat} {F : List (List Nat)}

theorem packing.empty (p : W.packing k F) (kp : 0<k)
    (zero : carries [] F) : F=[] := by
  cases F with
  | nil => rfl
  | cons B l =>
    obtain ⟨Y,r⟩ := p.sound B (by simp)
    have m := r.ndB.length_le_of_subset (zero B (by simp))
    rw [List.length_nil,r.lenB] at m
    omega

theorem packing.splitBound (p : W.packing k F) (k3 : 3≤k) (d : S.Nodup)
    (a : S⊆W.A) (keep : carries S F) (ne : S≠[])
    {t : List Nat} {b : Nat} (bal : balanced t) (l : t.length+1=k)
    (lo : t.length*b ≤ t.sum) (mass : S.length ≤ b+1+t.sum) :
    ∃ e∈S, F.length ≤ (Net.avoid F e).length+t.prod := by
  obtain ⟨x,hx,y,hy,n,u,e,es,j⟩ := p.takeOne k3 d a keep ne
  have h := W.skipSize S x y
  have sub := W.skipSub S x y
  have bb := u.mono (ndPick _ d) sub
  have s := increment (S:=W.skip S x y) (ndPick _ d) (fun _ z => a (sub z)) bb hx hy n
    (h:=k-2) (b:=b) (L:=t.sum)
    (by rw [show k-2+1=t.length by omega]; exact lo) (by omega)
  rw [show k-2+1=k-1 by omega] at s
  exact ⟨e,es,Nat.le_trans j (Nat.add_le_add (Nat.le_refl _) (s.le bal (by omega) rfl))⟩

theorem optimum {S : List Nat} {F : List (List Nat)} {p : List Nat}
    (k3 : 3≤k) (pack : W.packing k F) (d : S.Nodup) (a : S⊆W.A)
    (keep : carries S F) (bal : balanced p) (l : p.length=k)
    (mass : S.length ≤ p.sum) : F.length≤p.prod := by
  by_cases emp : S=[]
  · subst S
    rw [pack.empty (by omega) keep]
    exact Nat.zero_le _
  obtain ⟨b,t,e,tb,cb,lo⟩ := topSplit bal
    (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr emp) mass)
  have g := e.length_eq
  rw [List.length_cons,l] at g
  rw [permSum e,List.sum_cons] at mass
  obtain ⟨j,hj,u⟩ := pack.splitBound k3 d a keep emp tb g.symm lo mass
  have q := (List.perm_cons_erase hj).length_eq
  rw [List.length_cons] at q
  have v := optimum k3 (pack.avoid j) (d.erase j)
    (fun _ h => a (List.mem_of_mem_erase h)) (keep.avoid j)
    cb (by rw [List.length_cons,g]) (by rw [List.sum_cons]; omega)
  rw [permProd e,List.prod_cons,Nat.succ_mul]
  rw [List.prod_cons] at v
  omega
termination_by S.length
decreasing_by simp_all only [List.length_cons]; omega

theorem packing.balancedBound {p : List Nat} (pack : W.packing k F)
    (k3 : 3≤k) (bal : balanced p) (l : p.length=k)
    (mass : W.A.length≤p.sum) : F.length≤p.prod := by
  exact optimum k3 pack W.na (fun _ d => d)
    (fun B h => by obtain ⟨_,r⟩ := pack.sound B h; exact r.b) bal l mass
end Net
end
end Even
#print axioms Even.Net.packing.balancedBound
