import Volume
namespace Even.Host
open Classical
noncomputable section


/- A standard elementary clique-minor bound by contraction and passing
to a neighborhood. With no K5 minor this suffices in place of Euler. -/
variable {H : Host} {S T : Bag} {L M Q : List Bag}

theorem pullPair (s : S∈L) (t : T∈L) (n : S≠T) : ∃ M, L.Perm (S::T::M) := by
  have p := List.perm_cons_erase s
  have h := (List.mem_cons.mp (p.subset t)).resolve_left n.symm
  exact ⟨_,p.trans (.cons S (List.perm_cons_erase h))⟩

theorem cluster.separate (c : H.cluster L) (s : S∈L) (t : T∈L) (n : S≠T) :
    separated S T := by
  obtain ⟨_,p⟩ := pullPair s t n
  exact (c.permute p).sep (List.mem_cons_self ..)

def guards (H : Host) (Q L : List Bag) :=
  ∀ T∈L, ∀ S∈Q, separated T S ∧ H.touches T S

theorem guards.pair (g : H.guards Q L) (q : H.clique Q) (c : H.cluster L)
    (s : S∈L) (t : T∈L) (a : H.near S T) : H.clique (S::T::Q) := by
  apply (q.cons (c.ok T t) (g T t)).cons (c.ok S s)
  intro U h
  rcases List.mem_cons.mp h with rfl|u
  · exact ⟨c.separate s t a.1,a.2⟩
  · exact g _ s _ u

theorem guards.grow (g : H.guards Q L) (c : H.cluster L) (s : S∈L) :
    H.guards (S::Q) (H.around L S) := by
  intro T h U u
  obtain ⟨t,e⟩ := memPick.mp h
  rcases List.mem_cons.mp u with rfl|m
  · exact ⟨c.separate t s e.rev.1,e.rev.2⟩
  · exact g _ t _ m

theorem guards.shrink (g : H.guards Q L) (e : L.Perm (S::T::M)) :
    H.guards Q (merge S T::M) := by
  intro U h W w
  rcases List.mem_cons.mp h with rfl|u
  · have a := g S (e.symm.subset (by simp)) W w
    have b := g T (e.symm.subset (by simp)) W w
    exact ⟨fun x m z => Or.elim m (fun r => a.1 x r z) (fun r => b.1 x r z),
      touches.mergeLeft.mpr (Or.inl a.2)⟩
  · exact g U (e.symm.subset (by simp [u])) W w

theorem planar.dense (p : H.planar) {L Q : List Bag} (r : Nat) (q : H.clique Q)
    (len : Q.length+r=3) (c : H.cluster L) (g : H.guards Q L)
    (pos : 0<L.length) (d : 2^r*L.length ≤ H.volume L) : False := by
  obtain ⟨A,a,B,b,f⟩ := findPair (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) pos) d)
  match r with
  | 0 => exact p.ban (g.pair q c a b f) (by simp;omega)
  | r+1 =>
    by_cases low : ∃ S∈L, ∃ T∈L, H.near S T ∧ H.co L S T < 2^r
    · obtain ⟨S,s,T,t,h,l⟩ := low
      obtain ⟨M,e⟩ := pullPair s t h.1
      have hlen := e.length_eq
      simp only [List.length_cons] at hlen
      have cc := c.permute e
      rw [coPerm _ _ _ e,coTail] at l
      rw [volumePerm _ e,volumeContract cc h] at d
      have dl : 2^(r+1)*(merge S T::M).length ≤ H.volume (merge S T::M) := by
        rw [show L.length=(merge S T::M).length+1 from e.length_eq,Nat.mul_succ] at d
        rw [Nat.pow_succ] at d ⊢
        omega
      exact p.dense (r+1) q len (cc.contract h.2) (g.shrink e) (by simp) dl
    · have bound : ∀ T∈H.around L A, 2^r ≤ H.weightIn (H.around L A) T := by
        intro T t
        have m := memPick.mp t
        exact Nat.le_of_not_lt (fun u => low ⟨A,a,T,m.1,m.2,u⟩)
      have v := totalMono (f:=fun _ => 2^r) bound
      rw [totalConst] at v
      have ne : B∈H.around L A := memPick.mpr ⟨b,f⟩
      exact p.dense r (q.cons (c.ok A a) (g A a)) (by simp;omega) (c.sub _) (g.grow c a)
        (List.length_pos_of_mem ne) v
termination_by (r,L.length)
decreasing_by
  · apply Prod.Lex.right
    simp only [List.length_cons] at *
    omega
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem planar.vol (p : H.planar) (c : H.cluster L) : H.volume L ≤ 8*L.length := by
  match L with
  | [] => exact Nat.le_refl _
  | _::_ =>
    have empty : H.clique [] := ⟨⟨by simp,by simp⟩,by simp⟩
    exact Nat.le_of_not_gt fun e => p.dense 3 empty rfl c (by simp [guards])
      (by simp) (Nat.le_of_lt e)

theorem pointNear : H.near (point x) (point y) ↔ H.adj x y := by
  constructor
  · rintro ⟨_,a,h,b,g,e⟩
    unfold point at h g
    exact h ▸ g ▸ e
  · intro e
    have n : x≠y := fun h => H.ir (h ▸ e)
    exact ⟨(pointApart n).ne (pointBranch (H.closed _ _ e)),pointTouch e⟩

theorem planar.budget (p : H.planar) (G : Core) (same : G.adj=H.adj) :
    G.edgeBudget H.V := by
  intro W s d
  let row := fun x => (pick W (H.adj x)).map (fun y => (x,y))
  refine ⟨W.flatMap row,?_,?_⟩
  · have l := p.vol (cluster.singletons s d)
    rw [List.length_map] at l
    apply Nat.le_trans _ l
    rw [List.length_flatMap]
    unfold volume total
    rw [List.map_map]
    apply Nat.le_of_eq
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    change (row x).length=H.weightIn _ (point x)
    unfold row weightIn total
    rw [List.length_map,List.map_map]
    change _=total W (fun t => one (H.near (point x) (point t)))
    simp only [pointNear,totalPick]
  · intro x hx y hy e
    rw [same] at e
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,memPick.mpr ⟨hy,e⟩,rfl⟩⟩
end
end Even.Host
