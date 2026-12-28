import Prune
namespace Even.Host
open Classical
noncomputable section


structure tough (n : Nat) (R : Nat → Nat → Prop) : Prop where
  ir : ∀ i, i<n → ¬R i i
  triple : ∀ i, i<n → ∃ j, j<n ∧ R i j ∧ ∃ k, k<n ∧ R i k ∧ ∃ l,
    l<n ∧ R i l ∧ j≠k ∧ j≠l ∧ k≠l

theorem toughFive : tough 5 (fun i j => i≠j) := by
  refine ⟨by simp,?_⟩
  intro i _
  by_cases a : i=0
  · exact ⟨1,by decide,by omega,2,by decide,by omega,3,by omega⟩
  by_cases b : i=1
  · exact ⟨0,by decide,a,2,by decide,by omega,3,by omega⟩
  by_cases c : i=2
  · exact ⟨0,by decide,a,1,by decide,b,3,by omega⟩
  exact ⟨0,by decide,a,1,by decide,b,2,by omega⟩

theorem toughSix : tough 6 across := by
  unfold across
  refine ⟨by intros;omega,?_⟩
  intro i _
  by_cases a : i<3
  · exact ⟨3,by decide,by omega,4,by decide,by omega,5,by omega⟩
  · exact ⟨0,by decide,by omega,1,by decide,by omega,2,by omega⟩

def uses (n : Nat) (B : Nat → Bag) (X : Bag) := ∀ i, i<n → within (B i) X
def level (L : List Nat) (t : Nat) : Bag := fun x => x∈L ∨ x<t
def orderLight (H : Host) (L : List Nat) := ∀ x, x∉L → H.light (level L (x+1)) x

variable {H : Host} {n x : Nat} {L : List Nat} {X : Bag}
  {R : Nat → Nat → Prop} {B : Nat → Bag}
theorem modelOf.remains (m : H.modelOf n R B) (r : tough n R) (g : H.light X x)
    (f : uses n B X) (i : Nat) (hi : i<n) : ∃ y, trim x (B i) y := by
  by_cases e : ∃ y, trim x (B i) y
  · exact e
  obtain ⟨a,b,h⟩ := g.pair
  have one : ∀ z, B i z → z=x := by
    intro z hz
    by_cases u : z=x
    · exact u
    · exact False.elim (e ⟨z,hz,u⟩)
  have t : ∀ j, j<n → R i j → ∃ y, B j y ∧ (y=a ∨ y=b) := by
    intro j hj l
    obtain ⟨z,hz,y,hy,v⟩ := m.edge _ hi _ hj l
    rw [one z hz] at v
    exact ⟨y,hy,h y (f j hj y hy) v⟩
  obtain ⟨j,hj,u,k,hk,v,l,hl,w,jk,jl,kl⟩ := r.triple _ hi
  obtain ⟨y,hy,py⟩ := t _ hj u
  obtain ⟨z,hz,pz⟩ := t _ hk v
  obtain ⟨d,hd,pd⟩ := t _ hl w
  have yz : y≠z := fun q => m.sep _ hj _ hk jk _ hy (q.symm ▸ hz)
  have yd : y≠d := fun q => m.sep _ hj _ hl jl _ hy (q.symm ▸ hd)
  have zd : z≠d := fun q => m.sep _ hk _ hl kl _ hz (q.symm ▸ hd)
  omega

theorem modelOf.trim (m : H.modelOf n R B) (r : tough n R) (g : H.light X x)
    (f : uses n B X) : H.modelOf n R (fun i => Host.trim x (B i)) := by
  have h := m.remains r g f
  refine ⟨fun i hi => g.remove (m.ok _ hi) (f i hi) (h i hi),
    fun _ hi _ hj ne u a b => m.sep _ hi _ hj ne u a.1 b.1,?_⟩
  intro i hi j hj e
  have ne : i≠j := fun t => r.ir _ hj (t ▸ e)
  exact g.preserve (m.ok _ hi) (m.ok _ hj) (f _ hi) (f _ hj) (h _ hi) (h _ hj)
    (m.sep _ hi _ hj ne) (m.edge _ hi _ hj e)

theorem orderLight.descend (p : H.orderLight L) (r : tough n R) (t : Nat)
    (m : H.modelOf n R B) (f : uses n B (level L t)) :
    ∃ C, H.modelOf n R C ∧ uses n C (fun x => x∈L) := by
  induction t generalizing B with
  | zero =>
    exact ⟨B,m,fun i hi x h => (f i hi x h).resolve_right (Nat.not_lt_zero _)⟩
  | succ t ih =>
    by_cases v : t∈L
    · apply ih m
      intro i hi x h
      rcases f _ hi x h with b|b
      · exact Or.inl b
      by_cases u : x=t
      · exact Or.inl (u.symm ▸ v)
      · exact Or.inr (by omega)
    · apply ih (m.trim r (p t v) f)
      intro i hi x h
      rcases f _ hi x h.1 with b|b
      · exact Or.inl b
      have a := h.2
      exact Or.inr (by omega)

theorem orderLight.reduce (p : H.orderLight L) (r : tough n R) (m : H.hasMinor n R) :
    ∃ C, H.modelOf n R C ∧ uses n C (fun x => x∈L) := by
  obtain ⟨B,h⟩ := m
  apply p.descend r (H.V.sum+1) h
  intro i hi x b
  have e := (h.ok _ hi).inside _ b
  have l := (List.perm_cons_erase e)
  have j := permSum l
  rw [List.sum_cons] at j
  exact Or.inr (by omega)

end
end Even.Host
