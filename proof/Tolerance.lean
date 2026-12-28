import IntegerExtremum
namespace Even
open Classical
noncomputable section


/- Natural-number relative error. NearN R a p means the loss against
the target a is at most a/R. -/
def NearN (R a p : Nat) := R*a ≤ R*p+a

variable {q p a Q R J h b n r : Nat}

theorem NearN.raise (z : NearN R a p) (g : p≤q) : NearN R a q := by
  have u := Nat.mul_le_mul_left R g
  unfold NearN at *
  omega

theorem NearN.lower (z : NearN R a p) (g : Q≤R) : NearN Q a p := by
  unfold NearN at *
  by_cases e : a≤p
  · have v := Nat.mul_le_mul_left Q e
    omega
  · have v := Nat.mul_le_mul_left (R-Q) (Nat.le_of_not_le e)
    have t := Nat.mul_le_mul_right a g
    have k := Nat.mul_le_mul_right p g
    rw [Nat.sub_mul,Nat.sub_mul] at v
    omega

theorem NearN.positive (z : NearN R a p) (m : 2≤R) (pos : 0<a) : 0<p := by
  unfold NearN at z
  have u := Nat.mul_le_mul_right a m
  by_cases e : p=0
  · rw [e,Nat.mul_zero] at z
    omega
  · omega

theorem NearN.mul (z : NearN R a p) (w : Nat) : NearN R (a*w) (p*w) := by
  have v := Nat.mul_le_mul_right w z
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at v
  exact v

theorem NearN.cancel (z : NearN R (a*n) (p*n)) (np : 0<n) : NearN R a p := by
  apply Nat.le_of_mul_le_mul_right _ np
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  exact z

theorem NearN.relax (g : R*a≤R*p+J*a) (b : J*Q≤R) (jp : 0<J) : NearN Q a p := by
  by_cases e : p≤a
  · have t := Nat.mul_le_mul_right (a-p) b
    rw [Nat.mul_sub,Nat.mul_sub] at t
    have q := Nat.mul_le_mul_left (J*Q) e
    have r := Nat.mul_le_mul_left R e
    apply Nat.le_of_mul_le_mul_left _ jp
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_le e)) (Nat.le_add_right _ _)

theorem closePower (s : a≤b) (c : NearN R b a) (h : Nat) :
    R*b^h ≤ R*a^h+h*b^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have l := Nat.mul_le_mul_right b ih
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_succ] at l
    have k := Nat.mul_le_mul_right (a^h) c
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm a (a^h),←Nat.pow_succ] at k
    have v := Nat.mul_le_mul_left b (Nat.pow_le_pow_left s h)
    rw [Nat.mul_comm b (b^h),←Nat.pow_succ] at v
    rw [Nat.mul_comm (a^h) b] at l
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at l k v
    omega

theorem NearN.inflate (z : NearN R (a^h) p) (s : a≤b) (c : NearN R b a)
    (g : (h+1)*Q≤R) : NearN Q (b^h) p := by
  apply NearN.relax (R:=R) _ g (by omega)
  have v := closePower s c h
  have u := Nat.pow_le_pow_left s h
  rw [Nat.succ_mul]
  unfold NearN at z
  omega

theorem NearN.divide (u : NearN R (a^(h+1)) p) (ap : 0<a) (z : p≤b*q)
    (w : R*b ≤ R*a + h*a) (g : (h+1)*Q ≤ R) : NearN Q (a^h) q := by
  by_cases v : q ≤ a^h
  · have t := Nat.mul_le_mul_right q w
    rw [Nat.add_mul] at t
    have b1 := Nat.mul_le_mul_left R z
    have b2 := Nat.mul_le_mul_left (h*a) v
    rw [Nat.mul_assoc h a (a^h),Nat.mul_comm a (a^h),←Nat.pow_succ,Nat.succ_eq_add_one] at b2
    rw [←Nat.mul_assoc] at b1
    rw [Nat.mul_assoc R a q,Nat.mul_comm a q,←Nat.mul_assoc] at t
    have j : NearN Q (a^(h+1)) (q*a) := by
      apply NearN.relax (R:=R) _ g (by omega)
      rw [Nat.succ_mul,←Nat.mul_assoc]
      unfold NearN at u
      omega
    rw [Nat.pow_succ] at j
    exact j.cancel ap
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_le v)) (Nat.le_add_right _ _)

end
end Even
