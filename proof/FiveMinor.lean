import Sparse

/- A monochromatic cycle forces a K5 minor. We use only the case with
   three singleton branches. The two larger branches are constructed below. -/
namespace Even.Core
open Classical
noncomputable section
def linked (G : Core) (S : Nat → Prop) :=
  ∀ p : Nat → Prop, (∃ x, S x ∧ p x) →
    (∀ x, S x → p x → ∀ y, S y → G.adj x y → p y) → ∀ x, S x → p x
def hit (G : Core) (S : Nat → Prop) (x : Nat) := ∃ y, S y ∧ G.adj x y
def noFive (G : Core) :=
  ∀ a b c, G.adj a b → G.adj b c → G.adj c a →
    ∀ S T : Nat → Prop, G.linked S → G.linked T →
    (∀ x, S x → x≠a ∧ x≠b ∧ x≠c ∧ ¬T x) →
    (∀ x, T x → x≠a ∧ x≠b ∧ x≠c) →
    G.hit S a → G.hit S b → G.hit S c → G.hit T a → G.hit T b → G.hit T c →
    (∃ x, S x ∧ G.hit T x) → False

def outside (G : Core) (V : List Nat) (i x : Nat) :=
  (x∈G.U ∧ x≠i) ∨ (x∈V ∧ G.classed x ∧ G.label x≠i)
def filled (G : Core) (V : List Nat) :=
  ∀ i ∈ G.U, ∃ x∈V, x∉G.U ∧ G.label x=i
def remnant (C : List Nat) (a b x : Nat) := x∈C ∧ x≠a ∧ x≠b

variable {G : Core} {V C : List Nat} {a b : Nat}
theorem filledFrom {m : Nat} (mp : 0<m) (floor : ∀ x∈G.sizes V, m≤x) :
    G.filled V := by
  intro i hi
  have e := floor (G.cell V i).length (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact memberPick (Nat.lt_of_lt_of_le mp e)

theorem linkedFrom {S : Nat → Prop} (root : Nat)
    (grow : ∀ p : Nat → Prop, p root →
      (∀ x, S x → p x → ∀ y, S y → G.adj x y → p y) → ∀ x, S x → p x) :
    G.linked S := by
  intro p h s
  by_cases r : p root
  · exact grow p r s
  obtain ⟨x,sx,px⟩ := h
  have z : ∀ u, S u → ¬p u :=
    grow (fun y => ¬p y) r (fun i si ni j sj e pj => ni (s j sj pj i si (G.sym e)))
  exact False.elim (z x sx px)

theorem outsideLinked (t : G.Tour) (f : G.filled V) {i : Nat} (hi : i∈G.U) :
    G.linked (G.outside V i) := by
  apply linkedFrom (G.nxt i)
  intro p root step
  have good : ∀ j∈G.U, j≠i → p j := by
    refine t.orbit (fun j => j≠i → p j) ⟨i,hi,fun n => False.elim (n rfl)⟩ ?_
    intro j hj h ne
    by_cases eq : j=i
    · subst j
      exact root
    obtain ⟨x,v,n,l⟩ := f j hj
    have cx : G.classed x := ⟨n,l.symm ▸ hj⟩
    have ox : G.outside V i x := Or.inr ⟨v,cx,fun g => eq (l.symm.trans g)⟩
    have a := left cx
    have b := right cx
    rw [l] at a b
    have q := step j (Or.inl ⟨hj,eq⟩) (h eq) x ox (G.sym a)
    exact step x ox q _ (Or.inl ⟨G.step hj,ne⟩) b
  intro x hx
  rcases hx with ⟨h,n⟩|⟨h,c,n⟩
  · exact good x h n
  · exact step _ (Or.inl ⟨c.2,n⟩) (good _ c.2 n) x (Or.inr ⟨h,c,n⟩) (G.sym (left c))

namespace Cycle
variable (c : G.Cycle C)
include c

theorem secondNbr (ha : a∈C) (b : Nat) :
    ∃ z, remnant C a b z ∧ G.adj a z := by
  obtain ⟨x,hx,y,hy,ne,e⟩ := c.two a ha
  have ax := (e x hx).mpr (Or.inl rfl)
  have ay := (e y hy).mpr (Or.inr rfl)
  by_cases q : x=b
  · exact ⟨y,⟨hy,fun h => G.ir (h ▸ ay),by omega⟩,ay⟩
  · exact ⟨x,⟨hx,fun h => G.ir (h ▸ ax),q⟩,ax⟩

theorem oneInward (ha : a∈C) (hb : b∈C) (ab : G.adj a b) {u y z : Nat}
    (u0 : u=a ∨ u=b) (ry : remnant C a b y) (rz : remnant C a b z)
    (ey : G.adj y u) (ez : G.adj z u) : y=z := by
  rcases u0 with rfl|rfl
  · exact (c.sat ha rz.1 hb rz.2.2 (G.sym ez) ab ry.1 (G.sym ey)).resolve_right ry.2.2
  · exact (c.sat hb rz.1 ha rz.2.1 (G.sym ez) (G.sym ab) ry.1 (G.sym ey)).resolve_right ry.2.1

theorem remnantLinked (ha : a∈C) (hb : b∈C) (ab : G.adj a b) :
    G.linked (remnant C a b) := by
  intro p h step z rz
  by_cases px : p z
  · exact px
  exfalso
  let S := fun y => remnant C a b y ∧ p y
  let T := fun y => remnant C a b y ∧ ¬p y
  obtain ⟨x,rx,xp⟩ := h
  have outS : ∀ y∈C, S y → ∀ u∈C, ¬S u → G.adj y u → u=a ∨ u=b := by
    intro y _ sy u uc ns e
    by_cases j : u=a ∨ u=b
    · exact j
    have r : remnant C a b u := ⟨uc,by omega,by omega⟩
    exact False.elim (ns ⟨r,step y sy.1 sy.2 u r e⟩)
  obtain ⟨y,yc,sy,u,uc,ns,e⟩ := c.cut S ⟨x,rx.1,rx,xp⟩ (fun h0 => px (h0 z rz.1).2)
  obtain ⟨t,tc,tt,v,vc,nt,f⟩ := c.cut T ⟨z,rz.1,rz,px⟩ (fun h0 => (h0 x rx.1).2 xp)
  have v0 : v=a ∨ v=b := by
    by_cases j : v=a ∨ v=b
    · exact j
    have r : remnant C a b v := ⟨vc,by omega,by omega⟩
    exact False.elim (nt ⟨r,fun vp => tt.2 (step v r vp t tt.1 (G.sym f))⟩)
  have avoid : ∀ j, S j → ¬G.adj j v := by
    intro j sj ev
    have e0 := c.oneInward ha hb ab v0 sj.1 tt.1 ev f
    exact tt.2 (e0 ▸ sj.2)
  have u0 := outS y yc sy u uc ns e
  have un : u≠v := fun eq => avoid y sy (eq ▸ e)
  apply c.noBridge S yc sy uc ns e
  intro i ic si j jc nj ij
  have j0 := outS i ic si j jc nj ij
  have jn : j≠v := fun eq => avoid i si (eq ▸ ij)
  have eq : j=u := by omega
  subst j
  exact ⟨c.oneInward ha hb ab u0 si.1 sy.1 ij e,rfl⟩

theorem mixedOfMinor (forbid : G.noFive) (t : G.Tour) (f : G.filled V) : G.mixed C := by
  intro i hi same
  have e1 : ∀ x∈C, G.adj i x := by
    intro x hx
    exact G.sym (((G.exactPair (same x hx).1 hi).mp (same x hx).2 i hi).mpr (Or.inl rfl))
  have e2 : ∀ x∈C, G.adj x (G.nxt i) := by
    intro x hx
    exact ((G.exactPair (same x hx).1 hi).mp (same x hx).2 _ (G.step hi)).mpr (Or.inr rfl)
  have nonempty : ∃ x∈C, True := by
    have l := c.len
    have g := G.size
    cases he : C with
    | nil => rw [he] at l; simp only [List.length_nil] at l; omega
    | cons x t => exact ⟨x,by simp,True.intro⟩
  obtain ⟨x,hx,_⟩ := nonempty
  obtain ⟨y,hy,_,_,_,q⟩ := c.two x hx
  have xy := (q y hy).mpr (Or.inl rfl)
  obtain ⟨b,rb,xb⟩ := c.secondNbr hx y
  obtain ⟨d,rd,yd⟩ := c.secondNbr hy x
  have outside : G.outside V i (G.nxt i) := Or.inl ⟨G.step hi,G.move hi⟩
  have dis : ∀ u∈C, ¬G.outside V i u := by
    intro u hu ou
    rcases ou with j|j
    · exact (same u hu).1 j.1
    · exact j.2.2 (same u hu).2
  obtain ⟨w,wv,wu,lw⟩ := f (G.prv i) (G.back hi)
  have ow : G.outside V i w := Or.inr ⟨wv,⟨wu,lw.symm ▸ G.back hi⟩,
    fun e => G.turn hi (lw.symm.trans e)⟩
  have iw : G.adj i w :=
    G.sym (((G.exactPair wu (G.back hi)).mp lw i hi).mpr (Or.inr (G.invert hi).symm))
  apply forbid i x y (e1 _ hx) xy (G.sym (e1 _ hy)) (remnant C x y) (G.outside V i)
    (c.remnantLinked hx hy xy) (outsideLinked t f hi)
  · intro u r
    exact ⟨fun g => (same u r.1).1 (g.symm ▸ hi),r.2.1,r.2.2,dis u r.1⟩
  · intro u ou
    refine ⟨?_,fun g => dis x hx (g ▸ ou),fun g => dis y hy (g ▸ ou)⟩
    rcases ou with j|j
    · exact j.2
    · exact fun g => j.2.1.1 (g.symm ▸ hi)
  · exact ⟨b,rb,e1 _ rb.1⟩
  · exact ⟨b,rb,xb⟩
  · exact ⟨d,⟨rd.1,rd.2.2,rd.2.1⟩,yd⟩
  · exact ⟨w,ow,iw⟩
  · exact ⟨_,outside,e2 _ hx⟩
  · exact ⟨_,outside,e2 _ hy⟩
  · exact ⟨b,rb,_,outside,e2 _ rb.1⟩
end Cycle
end
end Even.Core
