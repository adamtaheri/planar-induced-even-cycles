import Extract
namespace Even
open Classical
noncomputable section


/- Error accounting in integers. No asymptotic notation, real arithmetic
or external proof of concentration occurs in these estimates. -/
def splitScale (k Q : Nat) := 3*Q*k^k*(lowCost k+1)
def splitCutoff (k Q : Nat) := 3*Q*k^k*rareCost k (splitScale k Q)+1

theorem splitPositive {k Q : Nat} (h : 0<k) (q : 0<Q) : 0<splitScale k Q := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) q) (Nat.pow_pos h)) (by omega)

theorem downQualifies {k n I q Q : Nat} (le : q≤Q) (h : qualifies k n I Q) :
    qualifies k n I q := by
  unfold qualifies at *
  by_cases e : n^k ≤ k^k*I
  · have j := Nat.mul_le_mul_left q e
    rw [←Nat.mul_assoc] at j
    omega
  · have j := Nat.mul_le_mul_left (Q-q) (Nat.le_of_not_le e)
    rw [Nat.sub_mul,Nat.sub_mul,←Nat.mul_assoc,←Nat.mul_assoc] at j
    have u := Nat.mul_le_mul_right (n^k) le
    have b := Nat.mul_le_mul_right (k^k*I) le
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at b
    omega

theorem reduceMass {k n M I Q : Nat} (q : 0<Q) (mn : M≤n) (h : qualifies k n I Q) :
    qualifies k M I Q := by
  have a := Nat.pow_le_pow_left mn k
  have j : 1*(n^k-M^k) ≤ Q*(n^k-M^k) := Nat.mul_le_mul_right (n^k-M^k) q
  rw [Nat.one_mul,Nat.mul_sub] at j
  have u := Nat.mul_le_mul_left Q a
  unfold qualifies at *
  omega

theorem massClose {k n M I Q : Nat} (kp : 0<k) (np : 0<n)
    (mn : M≤n) (max : k^k*I ≤ M^k) (h : qualifies k n I Q) :
    Q*n ≤ Q*M+n := by
  have p := Nat.mul_le_mul_left Q max
  rw [←Nat.mul_assoc] at p
  have a : M^k ≤ M*n^(k-1) := by
    have j := Nat.mul_le_mul_left M (Nat.pow_le_pow_left mn (k-1))
    rw [Nat.mul_comm _ (M^(k-1)),←Nat.pow_succ,show (k-1).succ=k by omega] at j
    exact j
  have u := Nat.mul_le_mul_left Q a
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k-1) np)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm n,←Nat.pow_succ,
    show (k-1).succ=k by omega]
  unfold qualifies at h
  omega

theorem errorCost {k n Q m D : Nat} (kp : 0<k) (small : 3*Q*k^k*(m*D)≤n) :
    3*Q*k^k*(m*D*n^(k-1)) ≤ n^k := by
  rw [← Nat.mul_assoc]
  have j := Nat.mul_le_mul_right (n^(k-1)) small
  rw [Nat.mul_comm n,←Nat.pow_succ,show (k-1).succ=k by omega] at j
  exact j

theorem splitQualifies {k n Q M I : Nat} (kp : 0<k)
    (large : splitCutoff k Q ≤ n) (good : qualifies k n I (3*Q))
    (err : I ≤ M + n/splitScale k Q * lowCost k * n^(k-1)
      + rareCost k (splitScale k Q) * n^(k-1)) : qualifies k n M Q := by
  let R := splitScale k Q
  have a : 3*Q*k^k*((n/R)*lowCost k) ≤ n := by
    have j : 3*Q*k^k*lowCost k ≤ R :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    apply Nat.le_trans _ (Nat.div_mul_le_self n R)
    rw [show 3*Q*k^k*(n/R*lowCost k)=n/R*(3*Q*k^k*lowCost k) by ac_rfl]
    exact Nat.mul_le_mul_left _ j
  have b : 3*Q*k^k*(1*rareCost k R) ≤ n := by
    rw [Nat.one_mul]
    exact Nat.le_of_succ_le large
  have ea := errorCost kp a
  have eb := errorCost kp b
  rw [Nat.one_mul] at eb
  have s := Nat.mul_le_mul_left (3*Q*k^k) err
  rw [Nat.mul_add,Nat.mul_add,show 3*Q*k^k*M=3*(Q*k^k*M) by ac_rfl] at s
  unfold qualifies at *
  rw [Nat.mul_assoc] at good
  unfold R at ea eb
  omega

end
end Even
