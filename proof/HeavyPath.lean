import Traces
namespace Even
open Classical
noncomputable section


/- Quantitative stability for fixed-end path counts. The auxiliary
target mass per position may increase slightly after a deletion, which
is harmless for lower bounds on the original multiplicities. -/
def advance (h T P : Nat) := (h+3)*T + (h+1)*((h+1)*P)+2
def pathRate (T : Nat) : Nat → Nat
  | 0 => T+2
  | h+1 => productRate (h+1) (advance h T (pathRate T h))

theorem productLarge (h R : Nat) : R+2 ≤ productRate h R := by unfold productRate; omega
theorem pathLarge (h T : Nat) : T+2 ≤ pathRate T h := by
  cases h with
  | zero => exact Nat.le_refl _
  | succ h =>
    rw [pathRate]
    have j : T ≤ (h+3)*T := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_trans (by unfold advance; omega) (productLarge _ _)

namespace Net
variable {W : Net} {S : List Nat} {x y z a h T : Nat}

theorem shortTrace (d : S.Nodup) (u : S⊆W.A)
    (hx : x∈W.X) (hy : y∈W.X) (xy : x≠y) (tp : 2≤T) (ap : 0<a)
    (near : NearN T a (W.fixed S 1 x y).length) :
    W.trace S T a 1 x y := by
  have v := near.raise (shortFixed d W x y)
  obtain ⟨e,es,i,j⟩ := memberPick (v.positive tp ap)
  let f := fun n : Nat => if n=0 then x else y
  refine ⟨f,rfl,rfl,?_,?_,?_⟩
  · intro t ht
    by_cases b : t=0
    · subst t
      exact ⟨hx,e,es,i⟩
    · rw [show t=1 by omega]
      exact ⟨hy,e,es,j⟩
  · intro b hb c hc g
    unfold f at g
    split at g <;> split at g <;> omega
  · intro b hb
    rw [show b=0 by omega]
    exact v.raise (weightMono d u W x y)

theorem heavyPath (d : S.Nodup) (u : S⊆W.A) (hx : x∈W.X) (hy : y∈W.X) (xy : x≠y)
    (hp : 0<h) (tp : 2≤T) (size : pathRate T h ≤ a)
    (budget : S.length≤h*a)
    (near : NearN (pathRate T h) (a^h) (W.fixed S h x y).length) :
    W.trace S T a h x y := by
  induction h generalizing S x a with
  | zero => omega
  | succ h ih =>
    have j := pathLarge (h+1) T
    by_cases small : h=0
    · subst h
      rw [Nat.pow_one] at near
      exact shortTrace d u hx hy xy tp (by omega) (near.lower (by omega))
    let R := advance h T (pathRate T h)
    have rp : 0<R := by unfold R advance; omega
    have r1 : (h+3)*T≤R := by unfold R advance;omega
    have r2 : (h+1)*((h+1)*pathRate T h)≤R := by unfold R advance;omega
    have r3 := productLarge (h+1) R
    have r4 : R ≤ pathRate T (h+1) := by change R≤productRate (h+1) R; omega
    have pos := near.positive (by omega) (Nat.pow_pos (by omega))
    obtain ⟨z,hz,zx,recBound,twice⟩ := chooseNext d u (show 0<h by omega) hx pos
    let D := W.without S x
    have sub : D⊆W.A := fun _ o => u (memPick.mp o).1
    have nd : D.Nodup := ndPick _ d
    have fs := freeScore nd sub (show 0<h by omega) y
    have t : W.degree S x+D.length ≤ (h+1)*a :=
      Nat.le_trans (Nat.le_of_eq (complement S (fun e => W.I e x))) budget
    have cap : W.weight S x z ≤ W.degree S x := by
      apply (ndPick _ d).length_le_of_subset
      intro e he
      obtain ⟨j,k,_⟩ := memPick.mp he
      exact memPick.mpr ⟨j,k⟩
    obtain ⟨close,top,lo⟩ := weightedStep (h:=h) (R:=R) near size rp fs t cap twice
    have weight := NearN.relax lo r1 (by omega)
    let b := a+(a-W.degree S x)
    have ca : a≤b := Nat.le_add_right _ _
    have mass : D.length ≤ h*b := (shifted close (by omega : 0<h) t).1
    have rate := stepNear close top (near.lower r4) (by omega) recBound r2
    have smallRate : pathRate T h ≤ R := by
      have l := Nat.le_mul_of_pos_left (pathRate T h) (Nat.succ_pos h)
      have q := Nat.le_mul_of_pos_left ((h+1)*pathRate T h) (Nat.succ_pos h)
      exact Nat.le_trans l (Nat.le_trans q r2)
    have q : 0<(W.fixed D h z y).length := by
      by_cases a : (W.fixed D h z y).length=0
      · change _ ≤ _ * (W.fixed D h z y).length at recBound
        rw [a,Nat.mul_zero] at recBound
        omega
      · omega
    obtain ⟨J,v⟩ : ∃J,J∈W.fixed D h z y := by
      cases e : W.fixed D h z y with
      | nil => rw [e] at q; exact False.elim ((Nat.lt_irrefl 0) q)
      | cons J r => exact ⟨J,by simp⟩
    have next := ih nd sub hz (fixedMem v).2.2.ne (by omega) (by omega : pathRate T h≤b)
      mass rate
    exact next.cons ca d u hx weight (weight.positive tp (by omega))

end Net
end
end Even
