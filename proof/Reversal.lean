import Growth
namespace Even.Net
open Classical
noncomputable section


/- Reversal removes the current vertex entirely and pays at most the
maximum edge weight for prepending the missing edge. -/
variable {W : Net} {S B : List Nat} {h x y z a : Nat}

theorem reversed (d : S.Nodup) (u : S⊆W.A) (hp : 0<h)
    (hx : x∈W.X) (b : W.bounded S a) (y : Nat) :
    (W.fixed S (h+1) x y).length ≤ a*(W.free (W.without S x) h y).length := by
  let T := W.without S x
  let E := fun D => pick (W.fromX S x) (fun e => W.segment D (W.tip x e) y)
  let F := fun D => (E D).map (fun e => supp (e::D))
  have max : ∀ D∈W.free T h y, (F D).length ≤ a := by
    intro D hd
    unfold F
    rw [List.length_map]
    by_cases z : ∃e,e∈E D
    · obtain ⟨e,he⟩ := z
      obtain ⟨ex,f⟩ := memPick.mp he
      obtain ⟨v,n,_⟩ := tipOk u hx ex
      apply Nat.le_trans _ (b x hx (W.tip x e) v n.symm)
      apply (ndPick _ (ndPick _ d)).length_le_of_subset
      intro j hj
      obtain ⟨jx,g⟩ := memPick.mp hj
      have eq := f.rev.unique g.rev
      obtain ⟨q,r,t⟩ := tipOk u hx jx
      exact memPick.mpr ⟨(memPick.mp jx).1,(memPick.mp jx).2,(t _ v).mpr (Or.inr eq)⟩
    · cases eq : E D with
      | nil => exact Nat.zero_le _
      | cons e l => exact False.elim (z ⟨e,by rw [eq]; simp⟩)
  have sub : (W.fixed S (h+1) x y).map supp ⊆ (W.free T h y).flatMap F := by
    intro t ht
    obtain ⟨D,j,rfl⟩ := List.mem_map.mp ht
    obtain ⟨s,l,p⟩ := fixedMem j
    obtain ⟨e,ex,eb,r,m⟩ := p.headTail s u (by omega)
    have k := (List.perm_cons_erase eb).length_eq
    rw [List.length_cons] at k
    obtain ⟨C,hs,eq⟩ := pathsCover (h:=h) (ndPick _ d) m.rev r
      (by omega) (g:=fun _ => True) True.intro
    have v := (List.perm_cons_erase eb).trans (eq.cons e)
    exact List.mem_flatMap.mpr ⟨C,hs,List.mem_map.mpr
      ⟨e,memPick.mpr ⟨ex,m.reorder eq⟩,suppPerm v.symm⟩⟩
  have j := List.Nodup.length_le_of_subset (W.pathNd d _ _ _) sub
  rw [List.length_map] at j
  exact Nat.le_trans j (flatBound max)

theorem chooseNext (d : S.Nodup) (u : S⊆W.A) (hp : 0<h)
    (hx : x∈W.X) {y : Nat} (pos : 0<(W.fixed S (h+1) x y).length) :
    ∃ z∈W.X, z≠x ∧
      (W.fixed S (h+1) x y).length ≤
        W.degree S x*(W.fixed (W.without S x) h z y).length ∧
      2*(W.fixed S (h+1) x y).length ≤
        (W.degree S x + W.weight S x z)*(W.free (W.without S x) h y).length := by
  let L := W.fromX S x
  let T := W.without S x
  let f := fun e => (W.fixed T h (W.tip x e) y).length
  let M := (W.free T h y).length
  have step : (W.fixed S (h+1) x y).length ≤ total L f := firstStep d u hp x _
  have non : ∃e,e∈L := by
    cases eq : L with
    | nil =>
      rw [eq,totalNil] at step
      omega
    | cons e l => exact ⟨e,by simp⟩
  obtain ⟨e,he,a⟩ := attains non f
  obtain ⟨v,n,g⟩ := tipOk u hx he
  let z := W.tip x e
  refine ⟨z,v,n,?_,?_⟩
  · have j := totalMono (g:=fun _ => f e) a
    rw [totalConst,Nat.mul_comm] at j
    exact Nat.le_trans step j
  · let P := fun j => W.I j z
    have b : ∀ j∈L, f j+f j ≤ M + one (P j)*M := by
      intro j hj
      by_cases i : P j
      · have t : f j ≤ M := W.fixedFree T h _ y
        simp only [one,i,↓reduceIte,Nat.one_mul]
        omega
      · have ne : W.tip x j ≠ z := fun eq =>
          i ((tipOk u hx hj).2.2 _ v |>.mpr (Or.inr eq.symm))
        have bound : f j+f e ≤ M := W.fixedDisjoint T h y _ _ ne
        have j' := a j hj
        omega
    have c := totalMono b
    have sum : total L (fun j => one (P j)*M)=(pick L P).length*M := by
      suffices ∀ V, total V (fun j => one (P j)*M)=total V (fun j => one (P j))*M by
        simpa only [totalPick] using this L
      intro V
      induction V with
      | nil => simp
      | cons j q ih => rw [totalCons,totalCons,ih,Nat.add_mul]
    have m : (pick L P).length ≤ W.weight S x z := by
      apply (ndPick _ (ndPick _ d)).length_le_of_subset
      intro j hj
      obtain ⟨q,r⟩ := memPick.mp hj
      exact memPick.mpr ⟨(memPick.mp q).1,(memPick.mp q).2,r⟩
    rw [totalAdd,totalAdd,totalConst,sum,Nat.mul_comm M] at c
    rw [Nat.add_mul,Nat.two_mul]
    exact Nat.le_trans (Nat.add_le_add step step)
      (Nat.le_trans c (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right M m)))

end
end Even.Net
