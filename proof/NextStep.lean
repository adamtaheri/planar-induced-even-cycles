import Almost
namespace Even
open Classical
noncomputable section


/- Near equality at a fixed-end path chooses a large parallel class
whose continuation is still near optimal. -/
variable {h a R T Q p m d D b l : Nat}

theorem totalClose {L : List Nat} (u : ∀x∈L, NearN R a x) :
    R*(L.length*a) ≤ R*L.sum + L.length*a := by
  induction L with
  | nil => simp
  | cons i t ih =>
    have z := u i (by simp)
    have t := ih (fun x hx => u x (by simp [hx]))
    unfold NearN at z
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
    omega

theorem weightedStep (near : NearN (productRate (h+1) R) (a^(h+1)) p)
    (large : productRate (h+1) R ≤ a) (rp : 0<R)
    (u : Score h l D) (s : d+l≤(h+1)*a)
    (le : m≤d) (money : 2*p≤(d+m)*D) :
    NearN R a d ∧ R*d≤R*a+h*a ∧ R*a≤R*m+(h+3)*a := by
  obtain ⟨L,len,w,g⟩ := u
  let c := (d+m+1)/2
  have j : p≤c*L.prod := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans money (Nat.mul_le_mul (by unfold c;omega) g)
  have b : c≤d := by unfold c;omega
  have v := factorClose (L:=c::L) (by simp [len] : (c::L).length=h+1)
    (by rw [List.sum_cons]; omega)
    (near.raise j) large rp
  have k := v c (by simp)
  have z := totalClose (L:=L) (fun x hx => v x (List.mem_cons_of_mem _ hx))
  rw [len] at z
  have dz := Nat.mul_le_mul_left R (show d+L.sum≤(h+1)*a by omega)
  rw [Nat.mul_add,Nat.succ_mul,Nat.mul_add] at dz
  refine ⟨k.raise b,by omega,?_⟩
  have f := Nat.mul_le_mul_left R (show 2*c≤d+m+1 by unfold c;omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,show R*(2*c)=2*(R*c) by ac_rfl] at f
  have ra : R≤a := by unfold productRate at large;omega
  rw [Nat.add_mul]
  unfold NearN at k
  omega

theorem shifted (dnear : NearN R a d) (hp : 0<h) (s : d+l≤(h+1)*a) :
    let b := a+(a-d)
    l≤h*b ∧ NearN R b a := by
  have r : a≤d+(a-d) := by omega
  have z : a-d≤h*(a-d) := Nat.le_mul_of_pos_left _ hp
  unfold NearN at *
  dsimp only
  rw [Nat.mul_add h,Nat.mul_add R,Nat.mul_sub R]
  rw [Nat.succ_mul] at s
  constructor
  · omega
  · by_cases e : d≤a
    · have m := Nat.mul_le_mul_left R e
      omega
    · rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left R (Nat.le_of_not_le e))]
      omega

theorem stepNear (dnear : NearN R a d) (dhi : R*d≤R*a+h*a)
    (near : NearN R (a^(h+1)) p) (ap : 0<a) (w : p≤d*m)
    (slack : (h+1)*((h+1)*Q)≤R) :
    NearN Q ((a+(a-d))^h) m := by
  have z := near.divide ap w dhi slack
  have b : NearN R (a+(a-d)) a := by
    have u : R*(a-d) ≤ a := by
      rw [Nat.mul_sub]
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact dnear)
    unfold NearN
    rw [Nat.mul_add]
    omega
  have f : (h+1)*Q≤R :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) slack
  exact z.inflate (by omega) (b.lower f) (Nat.le_refl _)

end
end Even
