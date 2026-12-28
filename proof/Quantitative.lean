import TopTwo

/- A uniform finite neighborhood. Reduce the three error comparisons to
   one size cutoff and one relative tolerance, independent of the unknown count. -/
namespace Even
open Classical
noncomputable section

theorem linearPower {k u m : Nat} (rel : 4*k*u ≤ 4*k*m+u) (mu : m ≤ u)
    (d : Nat) : 4*k*u^d ≤ 4*k*m^d + d*u^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have a := Nat.mul_le_mul_right u ih
    have b : 4*k*m^d*u ≤ 4*k*m^(d+1)+m^d*u := by
      have j := Nat.mul_le_mul_right (m^d) rel
      rw [Nat.add_mul] at j
      rw [Nat.pow_succ]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using j
    have c := Nat.mul_le_mul_right u (Nat.pow_le_pow_left mu d)
    rw [Nat.pow_succ u,Nat.succ_mul d,←Nat.mul_assoc (4*k) (u^d),←Nat.mul_assoc d]
    rw [Nat.add_mul] at a
    omega

theorem ratioPower {k u m d : Nat} (kp : 0<k) (rel : 4*k*u ≤ 4*k*m+u)
    (dk : d≤k) : 3*u^d ≤ 4*m^d := by
  by_cases eq : m ≤ u
  · have a := linearPower rel eq d
    have b := Nat.mul_le_mul_right (u^d) dk
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [Nat.mul_assoc 4 k,Nat.mul_assoc 4 k] at a
    rw [←Nat.mul_assoc k,←Nat.mul_assoc k,Nat.mul_comm k 3,Nat.mul_comm k 4]
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  · have j := Nat.pow_le_pow_left (show u≤m by omega) d
    omega

theorem balancedFloor {s : List Nat} {m : Nat} (bal : balanced s)
    (sum : m*s.length ≤ s.sum) : ∀ x ∈ s, m ≤ x := by
  intro x hx
  by_cases h : m≤x
  · exact h
  have pe := List.perm_cons_erase hx
  have sub : ∀ y ∈ s.erase x, y ≤ m := by
    intro y hy
    have z := bal y (List.mem_of_mem_erase hy) x hx
    omega
  have j := sumUpper sub
  rw [pe.length_eq,permSum pe,List.length_cons,List.sum_cons,Nat.mul_succ] at sum
  omega

theorem dominance {K r m : Nat} (rp : 0<r) (kp : 0<K)
    (cut : 6*K*(r+1)<m) : K*(r+1)^2+2 < r*m := by
  have a : (r+1)^2 ≤ 4*r^2 := by
    have l := Nat.pow_le_pow_left (show r+1≤2*r by omega) 2
    rw [Nat.mul_pow] at l
    exact l
  have b := Nat.mul_le_mul_left K a
  have c := Nat.mul_lt_mul_of_pos_left cut rp
  have d : 6*K*r^2 ≤ r*(6*K*(r+1)) := by
    rw [show 6*K*r^2=r*(6*K*r) by grind]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have g := Nat.mul_pos kp (Nat.pow_pos (n:=2) rp)
  rw [show K*(4*r^2)=4*(K*r^2) by ac_rfl] at b
  rw [show 6*K*r^2=6*(K*r^2) by ac_rfl] at d
  omega

theorem comparison2 {K m k r D z : Nat} (k3 : 3≤k) (rp : 0<r) (kp : 0<K)
    (cut : 6*K*(r+1)<m) (cost : z ≤ K*m^(k-2)*(r+1)^2)
    (gap : 3*D≤4*m^(k-2)) : z+D < r*m^(k-1) := by
  have mp : 0<m := by omega
  have a := dominance rp kp cut
  have f := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n:=k-2) mp)
  rw [Nat.add_mul] at f
  rw [show K*(r+1)^2*m^(k-2) = K*m^(k-2)*(r+1)^2 by ac_rfl] at f
  rw [show r*m*m^(k-2) = r*m^(k-1) by
    rw [show k-1=k-2+1 by omega,Nat.pow_succ]; ac_rfl] at f
  omega

theorem comparison3 {K m k D z w : Nat} (k3 : 3≤k) (cut : 6*K<m)
    (cost : z ≤ K*m^(k-3)) (pin : w ≤ K*m^(k-3))
    (gap : 3*D ≤ 4*m^(k-2)) : z+D+w < 2*m^(k-2) := by
  have mp : 0<m := by omega
  have h := Nat.mul_lt_mul_of_pos_right cut (Nat.pow_pos (n:=k-3) mp)
  rw [Nat.mul_assoc 6 K,show m*m^(k-3)=m^(k-2) by
    rw [show k-2=k-3+1 by omega,Nat.pow_succ]; ac_rfl] at h
  omega

namespace Core

/-- L may be any positive common bound on n/m, the number of directed
edges divided by m, and the directed small-edge count divided by r+1. -/
structure Close (G : Core) (V : List Nat) (E S : List Edge) (p : Profile) (m L : Nat) : Prop where
  len : p.parts.length=G.U.length
  sum : p.parts.sum+G.U.length=V.length
  floor : ∀ x ∈ G.sizes V, m≤x
  LP : 0<L
  n : V.length ≤ L*m
  edges : E.length ≤ L*m
  small : S.length ≤ L*(G.remCount V+1)
  ratio : 4*G.U.length*p.u ≤ 4*G.U.length*m+p.u
  cutoff : 6*(2*L)^G.U.length*(G.remCount V+1)<m

variable {G : Core} {V : List Nat} {E S : List Edge} {p : Profile} {m L : Nat}

theorem Close.errorBound (h : G.Close V E S p m L) {d : Nat} (dk : d≤G.U.length) :
    G.error E S d ≤ (2*L)^G.U.length*m^(G.U.length-d)*(G.remCount V+1)^d := by
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left (2^G.U.length) (Nat.pow_le_pow_left h.edges (G.U.length-d)))
    (Nat.pow_le_pow_left h.small d))
  rw [Nat.mul_pow L m,Nat.mul_pow L (G.remCount V+1),Nat.mul_pow 2 L]
  have ll : L^G.U.length=L^(G.U.length-d)*L^d := by
    rw [←Nat.pow_add,show G.U.length-d+d=G.U.length by omega]
  rw [ll]
  exact Nat.le_of_eq (by ac_rfl)

theorem Close.near (h : G.Close V E S p m L) (d : V.Nodup) (sub : G.U ⊆ V) :
    G.Near V E S p m := by
  let k := G.U.length
  let K := (2*L)^k
  have k3 : 3≤k := G.size
  have pos : 0<K := Nat.pow_pos (Nat.mul_pos (by decide) h.LP)
  have cut : 6*K*(G.remCount V+1)<m := h.cutoff
  have m2 : 2≤m := by rw [Nat.mul_succ] at cut; omega
  have target : m*p.parts.length ≤ p.parts.sum := by
    have b := sumLower h.floor
    have sum := accounting d sub
    have ps := h.sum
    rw [h.len]
    rw [sized] at b
    omega
  have value : 2*m^(k-2) ≤ p.best := by
    have a := prodFloor (balancedFloor p.bal target)
    change m^p.parts.length ≤ p.best at a
    rw [h.len] at a
    apply Nat.le_trans _ a
    have l := Nat.pow_le_pow_right (n:=m) (by omega) (show 1≤k-(k-2) by omega)
    rw [Nat.pow_one] at l
    have b := Nat.mul_le_mul_right (m^(k-2)) (show 2≤m^(k-(k-2)) by omega)
    rw [← Nat.pow_add,show k-(k-2)+(k-2)=k by omega] at b
    exact b
  have gap : 3*p.gap ≤ 4*m^(k-2) := by
    have hb := prodBound (s:=p.rest) (n:=p.u)
      (fun y hy => p.maxPart (by simp [Profile.parts,hy]))
    have len : p.rest.length=k-2 := by
      have z : p.parts.length=k := h.len
      simp only [Profile.parts,List.length_cons] at z
      omega
    rw [len] at hb
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (ratioPower (by omega) h.ratio (by omega))
  have two : G.remCount V=0 → G.error E S 3 + p.gap + V.length^(k-3) < 2*m^(k-2) := by
    intro z
    have a := h.errorBound (d:=3) k3
    rw [z,Nat.zero_add,Nat.one_pow,Nat.mul_one] at a
    have pin : V.length^(k-3) ≤ K*m^(k-3) := by
      apply Nat.le_trans (Nat.pow_le_pow_left h.n _)
      rw [Nat.mul_pow]
      apply Nat.mul_le_mul_right
      apply Nat.le_trans (Nat.pow_le_pow_left (show L≤2*L by omega) _)
      exact Nat.pow_le_pow_right (Nat.mul_pos (by decide) h.LP) (by omega)
    rw [z,Nat.zero_add,Nat.mul_one] at cut
    exact comparison3 k3 cut a pin gap
  refine ⟨h.len,h.sum,by omega,h.floor,?_,?_,two⟩
  · intro rp
    exact comparison2 k3 rp pos cut (h.errorBound (by omega)) gap
  · intro z
    have a := two z
    omega

theorem Census.topTwoClose {F : List (List Nat)} (cat : G.Census V F)
    (h : G.Close V E S p m L) (pools : G.Pools E S) :
    F.length ≤ p.best ∧
    (F.length=p.best ↔ G.bestCase V p) ∧
    (¬G.bestCase V p → F.length+p.gap ≤ p.best) ∧
    (F.length+p.gap=p.best ↔ G.runnerCase V p) :=
  cat.topTwo (h.near cat.vertices cat.hubs) pools
end Core
end
end Even
#print axioms Even.Core.Census.topTwoClose
