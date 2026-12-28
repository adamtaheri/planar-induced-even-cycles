import ForkModels
namespace Even.Host
open Classical
noncomputable section


/- Removing a branch vertex with at most two mutually adjacent
   neighbors in the current support preserves all models with minimum
   pattern degree at least three. -/
structure light (H : Host) (X : Bag) (x : Nat) : Prop where
  pair : ∃ a b, ∀ y, X y → H.adj x y → y=a ∨ y=b
  chord : ∀ y, X y → H.adj x y → ∀ z, X z → H.adj x z → y≠z → H.adj y z

def trim (x : Nat) (S : Bag) : Bag := fun z => S z ∧ z≠x
def within (S X : Bag) := ∀ z, S z → X z
variable {H : Host} {X S T : Bag} {x : Nat}

theorem branch.internal (s : H.branch S) (e : S x) (v : ∃ a, trim x S a) :
    ∃ y, trim x S y ∧ H.adj x y := by
  by_cases p : ∃ y, trim x S y ∧ H.adj x y
  · exact p
  have step : ∀ y, S y → y=x → ∀ z, S z → H.adj y z → z=x := by
    rintro y _ rfl z h g
    by_cases ne : z=y
    · exact ne
    · exact False.elim (p ⟨z,⟨h,ne⟩,g⟩)
  obtain ⟨a,b,n⟩ := v
  exact False.elim (n (s.conn (fun z => z=x) ⟨x,e,rfl⟩ step a b))

theorem light.remove (m : H.light X x) (s : H.branch S) (w : within S X)
    (v : ∃ a, trim x S a) : H.branch (trim x S) := by
  refine ⟨v,fun y h => s.inside _ h.1,?_⟩
  intro p seed step z hz
  let r := fun y => (y≠x → p y) ∧ (y=x → ∃ a, trim x S a ∧ p a ∧ H.adj x a)
  have beginR : ∃ a, S a ∧ r a := by
    obtain ⟨a,h,j⟩ := seed
    exact ⟨a,h.1,fun _ => j,fun e => False.elim (h.2 e)⟩
  have advance : ∀ y, S y → r y → ∀ b, S b → H.adj y b → r b := by
    intro y hy ry b hb e
    constructor
    · intro n
      by_cases q : y=x
      · subst y
        obtain ⟨a,h,j,g⟩ := ry.2 rfl
        by_cases t : a=b
        · exact t ▸ j
        exact step a h j b ⟨hb,n⟩ (m.chord a (w a h.1) g b (w b hb) e t)
      · exact step y ⟨hy,q⟩ (ry.1 q) b ⟨hb,n⟩ e
    · intro q
      subst b
      have n : y≠x := fun j => H.ir (j ▸ e)
      exact ⟨y,⟨hy,n⟩,ry.1 n,H.sym e⟩
  exact (s.conn r beginR advance z hz.1).1 hz.2

theorem light.redirect (m : H.light X x) (s : H.branch S) (w : within S X)
    (v : ∃ a, trim x S a) (t : within T X) (d : separated S T)
    (n : ¬T x) (e : H.touches S T) : H.touches (trim x S) (trim x T) := by
  obtain ⟨a,ha,b,hb,g⟩ := e
  have k : trim x T b := ⟨hb,fun u => n (u ▸ hb)⟩
  by_cases q : a=x
  · subst a
    obtain ⟨y,h,r⟩ := s.internal ha v
    have ne : y≠b := fun eq => d y h.1 (eq.symm ▸ hb)
    exact ⟨y,h,b,k,m.chord y (w y h.1) r b (t b hb) g ne⟩
  · exact ⟨a,⟨ha,q⟩,b,k,g⟩

theorem light.preserve (m : H.light X x) (s : H.branch S) (t : H.branch T)
    (w : within S X) (z : within T X) (v : ∃ a, trim x S a) (u : ∃ a, trim x T a)
    (d : separated S T) (e : H.touches S T) : H.touches (trim x S) (trim x T) := by
  by_cases a : T x
  · exact (m.redirect t z u w d.rev (fun b => d x b a) e.rev).rev
  · exact m.redirect s w v z d a e

end
end Even.Host
