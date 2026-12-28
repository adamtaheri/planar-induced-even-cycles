import Tolerance
namespace Even
open Classical
noncomputable section


/- An explicit near-equality lemma for the integer product problem. If
a part falls short by more than a/Q, smoothing with a larger part gains
at least floor(a/(2Q))² times the product of the untouched parts. -/
def productRate (h Q : Nat) := 2*Q + (4*Q*h)^2 + 2

variable {h Q R a x y d p b m t : Nat}

theorem squeeze (u : NearN R a p) (s : p≤a) (b : m+2≤R)
    (l : p ≤ m*(a-p)) (ap : 0<a) : False := by
  have j := Nat.mul_le_mul_right (a-p) b
  rw [Nat.add_mul,Nat.mul_sub R] at j
  have r := Nat.mul_le_mul_left R s
  have z : 0<a-p := by
    by_cases g : a-p=0
    · rw [g,Nat.mul_zero] at l
      omega
    · omega
  have b1 := Nat.sub_le_iff_le_add.mpr (show R*a≤a+R*p by rw [Nat.add_comm]; exact u)
  have l1 : m*(a-p)+(a-p)≥a := Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le s).symm) (Nat.add_le_add_right l _)
  omega

theorem shiftProduct (lt : x+2*d ≤ y) (w : Nat) :
    x*(y*w)+d^2*w ≤ (x+d)*((y-d)*w) := by
  have a : (x+d)+d ≤ y := by omega
  have e : y = x+d+d + (y-(x+d+d)) := by omega
  generalize y-(x+d+d) = z at e
  have h : y-d=x+d+z := by omega
  rw [h,e]
  have m : (x+d)*((x+d+z)*w) =
      x*((x+d+d+z)*w)+d^2*w+d*z*w := by grind
  rw [m]
  omega

theorem bigPartLoss {r : List Nat} (tl : Q*x+a<Q*a) (xy : a≤y)
    (s : x+(y+r.sum) ≤ h*a) (u : NearN (productRate h Q) (a^h) (x*(y*r.prod)))
    (l : (x::y::r).length=h) (ap : productRate h Q≤a) (qp : 0<Q) : False := by
  let d := a/(2*Q)
  have c : 2*Q≤a := by unfold productRate at ap; omega
  have j : 0<2*Q := by omega
  have low : 0<d := (Nat.div_pos c j)
  have v : 2*Q*d ≤ a := Nat.mul_div_le _ _
  have w : a ≤ 4*Q*d := by
    have q := Nat.mod_add_div a (2*Q)
    have r := Nat.mod_lt a j
    rw [show 4*Q*d=2*(2*Q*d) by ac_rfl]
    change a%(2*Q)+2*Q*d=a at q
    have b : 2*Q ≤ 2*Q*d := Nat.le_mul_of_pos_right _ low
    omega
  have g : x+2*d≤y := by
    apply Nat.le_of_mul_le_mul_left _ qp
    rw [Nat.mul_add,show Q*(2*d)=2*Q*d by ac_rfl]
    have b := Nat.mul_le_mul_left Q xy
    omega
  have score : Score h (h*a) ((x+d)*((y-d)*r.prod)) :=
    ⟨(x+d)::(y-d)::r,l,by simp only [List.sum_cons]; omega,Nat.le_refl _⟩
  have o := Nat.le_trans (shiftProduct g r.prod) score.pow
  have t := Nat.mul_le_mul_left h w
  have j' : x*y≤(4*Q*h)^2*d^2 := by
    rw [←Nat.mul_pow,Nat.pow_two,show 4*Q*h*d=h*(4*Q*d) by ac_rfl]
    exact Nat.mul_le_mul (by omega) (by omega)
  have b := Nat.mul_le_mul_right r.prod j'
  rw [Nat.mul_assoc,Nat.mul_assoc] at b
  apply squeeze (m:=(4*Q*h)^2) u (by omega) (by unfold productRate; omega)
  · exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
  · exact Nat.pow_pos (by omega)

theorem factorClose {L : List Nat} (len : L.length=h) (mass : L.sum≤h*a)
    (near : NearN (productRate h Q) (a^h) L.prod) (size : productRate h Q≤a)
    (qp : 0<Q) : ∀ x∈L, NearN Q a x := by
  intro x hx
  by_cases c : Q*a≤Q*x+a
  · exact c
  have b : Q*x+a<Q*a := by omega
  have e := List.perm_cons_erase hx
  have le := e.length_eq.symm.trans len
  rw [permProd e,List.prod_cons] at near
  rw [permSum e,List.sum_cons] at mass
  by_cases j : ∃y∈L.erase x, a≤y
  · obtain ⟨y,hy,l⟩ := j
    have m := List.perm_cons_erase hy
    rw [permProd m,List.prod_cons] at near
    rw [permSum m,List.sum_cons] at mass
    exact False.elim (bigPartLoss b l mass near ((m.cons x).length_eq.symm.trans le) size qp)
  · have cap : ∀y∈L.erase x,y≤a :=
      fun y hy => Nat.le_of_not_ge (fun u => j ⟨y,hy,u⟩)
    have q := near.raise (Nat.mul_le_mul_left x (prodBound cap))
    rw [←le,List.length_cons,Nat.pow_succ,Nat.mul_comm _ a] at q
    have pos : 0<a := by unfold productRate at size; omega
    exact (q.cancel (Nat.pow_pos pos)).lower (by unfold productRate; omega)

theorem Mark.heavy (tag : Mark h (h*a) p b) (near : NearN (productRate h Q) (a^h) p)
    (size : productRate h Q≤a) (qp : 0<Q) : NearN Q a b := by
  obtain ⟨L,l,s,m,x,hx,e⟩ := tag
  exact (factorClose l s (near.raise m) size qp x hx).raise e

end
end Even
