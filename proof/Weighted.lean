import Deficit
namespace Even
open Classical
noncomputable section


/- A standalone weighted stability result, with all constants fixed by k
and T. No planar theorem or weighted asymptotic is assumed. -/
def quota (h T : Nat) := 2*ringRate h T*(h+2)
def concentrationRate (h T : Nat) := 3 * quota h T * (2*ringRate h T)

namespace Net
variable {W : Net} {F : List (List Nat)} {h T a : Nat}

theorem quotaLarge (h T : Nat) : ringRate h T ≤ quota h T := by
  unfold quota
  have u : 2*ringRate h T≤2*ringRate h T*(h+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem concentrationLarge (h T : Nat) : 0<concentrationRate h T := by
  have c := ringLarge h T
  have b := quotaLarge h T
  exact Nat.mul_pos (by omega) (by omega)

theorem stable (pack : W.packing (h+2) F) (k3 : 3≤h+2)
    (tp : 2≤T) (size : quota h T≤a) (mass : W.A.length ≤ (h+2)*a)
    (near : NearN (concentrationRate h T) (a^(h+2)) F.length) :
    W.bright (h+2) T a := by
  by_cases yes : W.bright (h+2) T a
  · exact yes
  exfalso
  let D := ringRate h T
  let L := quota h T
  let t := a/L
  have s : D≤a := Nat.le_trans (quotaLarge h T) size
  have keep : carries W.A F := fun B hb => by obtain ⟨Y,r⟩ := pack.sound B hb; exact r.b
  have bal : balanced (List.replicate (h+2) a) := by
    intro i hi j hj
    rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2]
    omega
  have gap := deficit k3 tp s (D:=D) rfl yes t 0
    (by rw [Nat.add_zero];exact Nat.mul_div_le a L)
    (List.replicate (h+2) a) bal (List.length_replicate)
    (by intro x hx; rw [(List.mem_replicate.mp hx).2];omega)
    W.na (fun _ j => j) mass (by simpa using mass) pack keep
  rw [show (List.replicate (h+2) a).prod = a^(h+2) by simp] at gap
  have p : 0<L := Nat.lt_of_lt_of_le (by have j := ringLarge h T; omega : 0<ringRate h T)
    (quotaLarge h T)
  have u : a<3*L*t := by
    have q : 0<t := Nat.div_pos size p
    have v := Nat.le_mul_of_pos_right L q
    have l := Nat.mod_lt a p
    have e : a%L+L*t=a := Nat.mod_add_div a L
    rw [Nat.mul_assoc]
    omega
  have m := Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (n:=h+1) (Nat.lt_of_lt_of_le p size))
  rw [Nat.mul_comm a (a^(h+1)),←Nat.pow_succ,show (h+1).succ=h+2 by omega,
    Nat.mul_assoc (3*L) t] at m
  have v := Nat.mul_le_mul_left (3*L) gap
  rw [Nat.mul_add,← Nat.mul_assoc (3*L) (2*D),←Nat.mul_assoc (3*L) (2*D)] at v
  change (3*L*(2*D))*(a^(h+2)) ≤ (3*L*(2*D))*F.length+a^(h+2) at near
  omega

end Net
end
end Even
#print axioms Even.Net.stable
