import Reversal
namespace Even.Net
open Classical
noncomputable section


/- An integer strengthening of the path dichotomy in the argument of
Lv, Győri, He, Salia, Tompkins and Zhu. The mark records a factor paid at
most the largest multiplicity, even in the reversed branch. -/
variable {W : Net} {S : List Nat} {h a b L x y : Nat}

theorem fixedScore (d : S.Nodup) (u : S⊆W.A) (hp : 0<h) (x y : Nat) :
    Score h S.length (W.fixed S h x y).length :=
  (freeScore d u hp y).mono (Nat.le_refl _) (W.fixedFree S h x y)

theorem markedPath (d : S.Nodup) (u : S⊆W.A) (bound : W.bounded S a)
    (hx : x∈W.X) (hy : y∈W.X) (xy : x≠y)
    (budget : h*b+a ≤ L) (mass : S.length+a ≤ L+b+1) :
    Mark (h+1) L (W.fixed S (h+1) x y).length a := by
  induction h generalizing L S x with
  | zero =>
    have p := Nat.le_trans (shortFixed d W x y) (bound _ hx _ hy xy)
    exact ⟨[a],rfl,by simpa using budget,by simpa using p,a,by simp,Nat.le_refl _⟩
  | succ h ih =>
    by_cases q : 0<(W.fixed S (h+1+1) x y).length
    · have rem : W.degree S x + (W.without S x).length = S.length :=
        complement S (fun e => W.I e x)
      let T := W.without S x
      have sub : T⊆S := fun _ j => (memPick.mp j).1
      have td : T.Nodup := ndPick _ d
      have ta : T⊆W.A := fun _ j => u (sub j)
      by_cases j : W.degree S x + h*b+a ≤ L
      · obtain ⟨z,hz,_,c,_⟩ := chooseNext d u (Nat.succ_pos _) hx q
        have pos : 0<(W.fixed T (h+1) z y).length := by
          have p := Nat.lt_of_lt_of_le q c
          exact Nat.pos_of_ne_zero (fun e => by
            change (W.fixed (W.without S x) (h+1) z y).length=0 at e
            rw [e,Nat.mul_zero] at p
            omega)
        obtain ⟨B,m⟩ : ∃B,B∈W.fixed T (h+1) z y := by
          cases e : W.fixed T (h+1) z y with
          | nil => rw [e] at pos; exact False.elim ((Nat.lt_irrefl 0) pos)
          | cons B s => exact ⟨B,by simp⟩
        have t := ih td ta (bound.mono td sub) hz (fixedMem m).2.2.ne
          (L:=L-W.degree S x) (by omega) (by unfold T; omega)
        exact t.cons (b:=W.degree S x) (by omega) c
      · have c := reversed d u (Nat.succ_pos h) hx bound y
        rw [Nat.succ_mul] at budget
        have t := freeScore td ta (Nat.succ_pos h) y
        exact t.tag (by unfold T; omega) c (Nat.le_refl _)
    · have n := Mark.zero (h+1) L a
      rw [show (W.fixed S (h+1+1) x y).length=0 by omega]
      exact n

/-- One identifier deleted from a largest parallel class. If the largest
balanced part is b+1 and the rest have sum L, its loss is bounded by
the product of those remaining parts. -/
theorem increment (d : S.Nodup) (u : S⊆W.A) (bound : W.bounded S a)
    (hx : x∈W.X) (hy : y∈W.X) (xy : x≠y)
    (budget : (h+1)*b ≤ L) (mass : S.length+a ≤ L+b+1) :
    Score (h+1) L (W.fixed S (h+1) x y).length := by
  by_cases h' : a≤b
  · rw [Nat.succ_mul] at budget
    exact (markedPath d u bound hx hy xy (by omega : h*b+a ≤ L) mass).forget
  · exact (fixedScore d u (Nat.succ_pos _) x y).mono (by omega) (Nat.le_refl _)

end
end Even.Net
