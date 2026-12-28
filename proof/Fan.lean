import SmallCore
import Construction
namespace Even.Bands
open Classical
noncomputable section


/- An explicit completion used only for testing forbidden minors.
   Join consecutive hubs and join hub zero to all other hubs. -/
def rim (k x y : Nat) := x<k ∧ y<k ∧ (x=0 ∨ y=0 ∨ x+1=y ∨ y+1=x)
def kernel (k : Nat) := [0,1,2,k,k+1]
def fan (a : List Nat) : Host where
  V := vertices a
  nd := vertexNd a
  adj := fun x y => x∈vertices a ∧ y∈vertices a ∧ x≠y ∧
    (spoke a.length x y ∨ spoke a.length y x ∨ mark a.length x y ∨ rim a.length x y)
  sym := by
    rintro x y ⟨u,v,n,l⟩
    refine ⟨v,u,n.symm,?_⟩
    rcases l with q|q|q|q
    · exact Or.inr (Or.inl q)
    · exact Or.inl q
    · exact Or.inr (Or.inr (Or.inl (by unfold mark at *;omega)))
    · exact Or.inr (Or.inr (Or.inr (by unfold rim at *;omega)))
  ir := fun h => h.2.2.1 rfl
  closed := fun _ _ h => h.1

variable {a : List Nat} {k x y : Nat}

theorem smallSpecial (h : 3≤k) (e : y=k ∨ y=k+1) (s : spoke k y x) : x≤2 := by
  have j := s.2.2
  rcases e with rfl|rfl
  · rw [Nat.mod_self] at j
    unfold succK at j
    split at j <;> omega
  · rw [Nat.add_mod_left,Nat.mod_eq_of_lt (show 1<k by omega)] at j
    unfold succK at j
    split at j <;> omega

theorem noCore (h : x∉kernel k) : 3≤x ∧ x≠k ∧ x≠k+1 := by
  simp [kernel] at h
  omega

theorem fanPair (h : 3≤a.length) (n : x∉kernel a.length) :
    ∃ i j, rim a.length i j ∧ ∀ y, Host.level (kernel a.length) (x+1) y →
      (fan a).adj x y → y=i ∨ y=j := by
  obtain ⟨x3,n1,n2⟩ := noCore n
  by_cases u : x<a.length
  · refine ⟨0,x-1,by unfold rim;omega,?_⟩
    intro z hz e
    have lev : z≤2 ∨ z=a.length ∨ z=a.length+1 ∨ z≤x := by
      simp [Host.level,kernel] at hz
      omega
    rcases e.2.2.2 with s|s|m|r
    · have v := s.1
      omega
    · have v := s.1
      have p := smallSpecial h (show z=a.length ∨ z=a.length+1 by omega) s
      omega
    · unfold mark at m
      omega
    · unfold rim at r
      omega
  · have less := Nat.mod_lt x (by omega : 0<a.length)
    refine ⟨x%a.length,succK a.length (x%a.length),?_,?_⟩
    · unfold rim succK
      split <;> omega
    intro z _ e
    rcases e.2.2.2 with s|s|m|r
    · exact s.2.2
    · exact False.elim (u s.2.1)
    · unfold mark at m
      omega
    · exact False.elim (u r.1)

theorem fanOrder (h : 3≤a.length) : (fan a).orderLight (kernel a.length) := by
  intro x n
  obtain ⟨i,j,t,v⟩ := fanPair h n
  refine ⟨⟨i,j,v⟩,?_⟩
  intro y hy e z hz g ne
  have u := v y hy e
  have w := v z hz g
  have q : rim a.length y z := by
    unfold rim at *
    omega
  exact ⟨e.2.1,g.2.1,ne,Or.inr (Or.inr (Or.inr q))⟩

theorem fanPlanar (h : 3≤a.length) : (fan a).planar := by
  apply (fanOrder h).planar rfl (a:=a.length) (b:=2) (by simp [kernel])
    (by simp [kernel]) (by omega)
  intro e
  rcases e.2.2.2 with s|s|m|r
  · have v := s.2.2
    rw [Nat.mod_self] at v
    unfold succK at v
    split at v <;> omega
  · have v := s.1
    omega
  · unfold mark at m
    omega
  · have v := r.1
    omega

theorem graphPlanar (h : 3≤a.length) (b : Bool) : (graph a b).planar := by
  apply (fanPlanar h).subgraph (G:=graph a b) (fun _ q => q)
  intro x y e
  have ne : x≠y := fun u => (graph a b).ir (u ▸ e)
  refine ⟨e.1,e.2.1,ne,?_⟩
  rcases e.2.2 with p|p|p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr (Or.inl p.2))

end
end Even.Bands
