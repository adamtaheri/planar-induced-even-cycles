import HeavyPath
namespace Even
open Classical
noncomputable section


/-- Precision needed for the path left by a heaviest edge class. -/
def ringRate (h T : Nat) := productRate (h+1) ((h+2)*pathRate T (h+1))

namespace Net
variable {W : Net} {S : List Nat} {x y a h T k : Nat}

def bright (W : Net) (k T a : Nat) :=
  ∃ o : Order k, o.U⊆W.X ∧ ∀i∈o.U, NearN T a (W.weight W.A i (o.nxt i))

theorem ringLarge (h T : Nat) : T+2 ≤ ringRate h T := by
  have a : pathRate T (h+1)≤(h+2)*pathRate T (h+1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_trans (pathLarge _ _) (Nat.le_trans (Nat.le_trans a (Nat.le_add_right _ _))
    (productLarge _ _))

theorem trace.lower {b : Nat} (p : W.trace S T b h x y) (u : a≤b) :
    W.trace S T a h x y := by
  obtain ⟨f,l,r,v,i,j⟩ := p
  exact ⟨f,l,r,v,i,fun t ht => (j t ht).drop u⟩

/-- A near-saturated deletion from a largest parallel class determines a
cycle with large multiplicity on every one of its edges. -/
theorem heavyRing (d : S.Nodup) (sub : S⊆W.A)
    (hx : x∈W.X) (hy : y∈W.X) (xy : x≠y)
    (b : W.bounded S (W.weight S x y)) (k3 : 3≤h+2) (tp : 2≤T)
    (size : ringRate h T ≤ a) (mass : S.length≤(h+2)*a)
    (near : NearN (ringRate h T) (a^(h+1))
      (W.fixed (W.skip S x y) (h+1) x y).length) :
    W.bright (h+2) T a := by
  let L := W.skip S x y
  let R := (h+2)*pathRate T (h+1)
  have lp := pathLarge (h+1) T
  have uq : pathRate T (h+1)≤R := Nat.le_mul_of_pos_left _ (by omega)
  have rp : 0<R := by omega
  have rr := productLarge (h+1) R
  have cap : R≤ringRate h T := Nat.le_trans (Nat.le_add_right _ _) rr
  have ld : L.Nodup := ndPick _ d
  have ls := W.skipSub S x y
  have su : L⊆W.A := fun _ h => sub (ls h)
  have t : W.weight S x y+L.length≤(h+1+1)*a := Nat.le_trans
    (Nat.le_of_eq (W.skipSize S x y)) mass
  have j : NearN R a (W.weight S x y) := by
    by_cases c : W.weight S x y≤a
    · have upper : h*a+W.weight S x y≤(h+1)*a := by rw [Nat.succ_mul];omega
      have v : L.length+W.weight S x y ≤ (h+1)*a+a+1 := by rw [Nat.succ_mul (h+1)] at t; omega
      exact (markedPath ld su (b.mono ld ls) hx hy xy upper v).heavy near size rp
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_le c)) (Nat.le_add_right _ _)
  obtain ⟨budget,err⟩ := shifted j (by omega : 0<h+1) t
  have v := (near.lower cap).inflate (Nat.le_add_right _ _) err
    (Nat.le_refl R)
  have path := heavyPath ld su hx hy xy (Nat.succ_pos _) tp
    (Nat.le_trans uq (Nat.le_trans cap (Nat.le_trans size (Nat.le_add_right _ _)))) budget v
  exact (path.lower (a:=a) (Nat.le_add_right _ _)).close k3 ((j.lower (by omega)).raise (weightMono d sub W x y))

end Net
end
end Even
#print axioms Even.Net.heavyRing
