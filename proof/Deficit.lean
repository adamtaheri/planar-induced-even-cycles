import HeavyRing
namespace Even
open Classical
noncomputable section


/- A quantitative deletion argument. In the absence of a heavy cycle,
every one of the first t deletions loses at least a^(k−1)/(2D) against
the corresponding balanced-product increment. -/
theorem floorEstimate {p : List Nat} {a D j h : Nat}
    (len : p.length=h+1) (lo : ∀x∈p, a≤x+j)
    (cost : 2*D*(h+1)*j ≤ a) : NearN (2*D) (a^(h+1)) p.prod := by
  have g : ∀ x∈p, a-j≤x := fun x hx => Nat.sub_le_iff_le_add.mpr (lo x hx)
  have l := prodFloor g
  rw [len] at l
  have t := powerError (Nat.sub_le a j) (show a≤a-j+j by omega) h
  have q := Nat.mul_le_mul_left (2*D) t
  have z := Nat.mul_le_mul_left (2*D) l
  have v := Nat.mul_le_mul_right (a^h) cost
  rw [Nat.mul_comm a (a^h),←Nat.pow_succ,Nat.succ_eq_add_one] at v
  rw [Nat.mul_add,← Nat.mul_assoc (2*D) ((h+1)*j),←Nat.mul_assoc (2*D) (h+1)] at q
  unfold NearN
  omega

namespace Net
variable {W : Net} {S : List Nat} {F : List (List Nat)} {h a T D : Nat}

theorem deficit (k3 : 3≤h+2) (tp : 2≤T) (size : ringRate h T≤a)
    (Ddef : D=ringRate h T) (no : ¬ W.bright (h+2) T a)
    (t j : Nat) (cost : 2*D*(h+2)*(t+j)≤a)
    (p : List Nat) (bal : balanced p) (len : p.length=h+2)
    (floor : ∀x∈p,a≤x+j)
    (d : S.Nodup) (sub : S⊆W.A) (ceiling : S.length≤(h+2)*a)
    (mass : S.length≤p.sum) (pack : W.packing (h+2) F) (keep : carries S F) :
    2*D*F.length + t*a^(h+1) ≤ 2*D*p.prod := by
  have dp := ringLarge h T
  have c : 0<2*D*(h+2) := Nat.mul_pos (by omega) (by omega)
  induction t generalizing j p S F with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (optimum k3 pack d sub keep bal len mass)
  | succ t ih =>
    have q := Nat.le_trans (Nat.le_mul_of_pos_left _ c) cost
    have cost' : 2*D*(h+2)*j≤a := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) cost
    by_cases emp : S=[]
    · subst S
      rw [pack.empty (by omega) keep,List.length_nil,Nat.mul_zero,Nat.zero_add]
      have v := floorEstimate (h:=h+1) len floor cost'
      have g := Nat.mul_le_mul_right (a^(h+1+1)) (show 2≤2*D by omega)
      have j := Nat.mul_le_mul_right (a^(h+1)) (show t+1≤a by omega)
      rw [Nat.mul_comm a (a^(h+1)),←Nat.pow_succ,Nat.succ_eq_add_one] at j
      unfold NearN at v
      omega
    obtain ⟨b,L,e,bb,bb',_⟩ := topSplit bal
      (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr emp) mass)
    have l := e.length_eq.symm.trans len
    rw [List.length_cons] at l
    have low : ∀ u∈L,a≤u+j :=
      fun u hu => floor u (e.symm.subset (List.mem_cons_of_mem _ hu))
    have next : ∀ u∈b::L,a≤u+(j+1) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|f
      · have z := floor (u+1) (e.symm.subset (by simp))
        omega
      · have z := low u f
        omega
    obtain ⟨x,hx,y,hy,ne,bnd,f,hf,cut⟩ := pack.takeOne k3 d sub keep emp
    rw [show h+2-1=h+1 by omega] at cut
    have neg : ¬ NearN D (a^(h+1)) (W.fixed (W.skip S x y) (h+1) x y).length := by
      intro g
      rw [Ddef] at g
      exact no (heavyRing d sub hx hy ne bnd k3 tp size ceiling g)
    have fl := floorEstimate (show L.length=h+1 by omega) low
      (Nat.le_trans (Nat.mul_le_mul_right j (Nat.mul_le_mul_left (2*D) (by omega))) cost')
    rw [permSum e,List.sum_cons] at mass
    have tlen := (List.perm_cons_erase hf).length_eq
    rw [List.length_cons] at tlen
    have prior := ih (j+1) (by rw [show t+(j+1)=t.succ+j by omega];exact cost)
      (b::L) bb' l next (d.erase f) (fun _ g => sub (List.mem_of_mem_erase g))
      (by omega) (by rw [List.sum_cons];omega) (pack.avoid f) (keep.avoid f)
    rw [permProd e,List.prod_cons,Nat.succ_mul b,Nat.mul_add,Nat.succ_mul t]
    rw [List.prod_cons] at prior
    have div := Nat.mul_le_mul_left (2*D) cut
    rw [Nat.mul_add,Nat.mul_assoc 2 D (W.fixed _ _ _ _).length] at div
    unfold NearN at fl neg
    rw [Nat.mul_assoc 2 D] at fl
    omega

end Net
end
end Even
