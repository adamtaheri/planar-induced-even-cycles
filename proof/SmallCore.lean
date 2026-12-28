import Peel
namespace Even.Host
open Classical
noncomputable section


variable {H G : Host} {n : Nat} {L : List Nat} {R : Nat → Nat → Prop} {B : Nat → Bag}

theorem modelOf.reps (m : H.modelOf n R B) (u : uses n B (fun x => x∈L)) :
    ∃ f : Nat → Nat, (∀ i, i<n → B i (f i)) ∧
      ((List.range n).map f).Nodup ∧ (List.range n).map f ⊆ L := by
  let f := fun i => if h : i<n then (m.ok i h).live.choose else 0
  have a : ∀ i, i<n → B i (f i) := by
    intro i hi
    simpa only [f,dite_eq_left hi] using (m.ok i hi).live.choose_spec
  refine ⟨f,a,ndMap List.nodup_range ?_,?_⟩
  · intro i hi j hj e
    have t := List.mem_range.mp hi
    have v := List.mem_range.mp hj
    by_cases g : i=j
    · exact g
    · exact False.elim (m.sep _ t _ v g _ (a _ t) (e.symm ▸ a _ v))
  · intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact u _ (List.mem_range.mp hi) _ (a _ (List.mem_range.mp hi))

theorem modelOf.size (m : H.modelOf n R B) (u : uses n B (fun x => x∈L)) : n≤L.length := by
  obtain ⟨_,_,d,s⟩ := m.reps u
  simpa using d.length_le_of_subset s

theorem modelOf.saturated (m : H.modelOf n (fun i j => i≠j) B)
    (u : uses n B (fun x => x∈L)) (l : L.length=n) :
    ∀ a∈L, ∀ b∈L, a≠b → H.adj a b := by
  obtain ⟨f,e,d,s⟩ := m.reps u
  have bnd := full d s (by simp [l])
  have one : ∀ i, i<n → ∀ x, B i x → f i=x := by
    intro i hi x h
    obtain ⟨j,hj,v⟩ := List.mem_map.mp (bnd (u _ hi _ h))
    by_cases q : i=j
    · exact q.symm ▸ v
    · have w := List.mem_range.mp hj
      exact False.elim (m.sep _ hi _ w q x h (v ▸ e _ w))
  intro a ha b hb n
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp (bnd ha)
  obtain ⟨j,w,rfl⟩ := List.mem_map.mp (bnd hb)
  have hi := List.mem_range.mp t
  have hj := List.mem_range.mp w
  obtain ⟨x,hx,y,hy,g⟩ := m.edge _ hi _ hj (fun z => n (congrArg f z))
  rwa [one _ hi x hx,one _ hj y hy]

theorem orderLight.planar (p : H.orderLight L) (l : L.length=5)
    {a b : Nat} (ha : a∈L) (hb : b∈L) (ne : a≠b) (missing : ¬H.adj a b) : H.planar := by
  constructor
  · intro m
    obtain ⟨_,h,u⟩ := p.reduce toughFive m
    exact missing (h.saturated u l a ha b hb ne)
  · intro m
    obtain ⟨_,h,u⟩ := p.reduce toughSix m
    have q := h.size u
    omega

theorem planar.subgraph (p : H.planar) (v : G.V ⊆ H.V)
    (e : ∀ x y, G.adj x y → H.adj x y) : G.planar := by
  have lift : ∀ n R, G.hasMinor n R → H.hasMinor n R := by
    rintro k P ⟨C,m⟩
    refine ⟨C,?_,m.sep,?_⟩
    · intro i hi
      have b := m.ok _ hi
      exact ⟨b.live,fun x h => v (b.inside _ h),
        fun a t s => b.conn a t (fun x hx px y hy g => s x hx px y hy (e _ _ g))⟩
    · intro i hi j hj q
      obtain ⟨x,hx,y,hy,g⟩ := m.edge _ hi _ hj q
      exact ⟨x,hx,y,hy,e _ _ g⟩
  exact ⟨fun h => p.1 (lift _ _ h),fun h => p.2 (lift _ _ h)⟩
end
end Even.Host
