import Density
namespace Even.Host
open Classical
noncomputable section


/- The particular five-branch obstruction in the counting proof is
   a complete minor with three singleton branches. -/
variable {H : Host} {G : Core} {S T : Bag} {x y : Nat}
theorem touchHit (eq : G.adj=H.adj) (e : G.hit S x) : H.touches (point x) S := by
  obtain ⟨u,m,g⟩ := e
  exact ⟨x,rfl,u,m,eq ▸ g⟩
theorem branchHit (eq : G.adj=H.adj) (c : G.linked S) (e : G.hit S x) :
    H.branch S := by
  have z : H.connected S := by
    unfold connected
    rw [←eq]
    exact c
  obtain ⟨u,m,g⟩ := e
  exact branchOfAdj z m (H.sym (eq ▸ g))

theorem awayPoint (s : ∀ u, S u → u≠x) : separated (point x) S :=
  fun u h e => s u e h

theorem planar.five (p : H.planar) (G : Core) (eq : G.adj=H.adj) : G.noFive := by
  intro a b c ab bc ca S T cs ct es et sa sb sc ta tb tc q
  rw [eq] at ab bc ca
  have bS := branchHit eq cs sa
  have bT := branchHit eq ct ta
  have ba := pointBranch (H.closed _ _ ab)
  have bb := pointBranch (H.closed _ _ bc)
  have bC := pointBranch (H.closed _ _ ca)
  have ac : a≠c := fun e => H.ir (e ▸ ca)
  have ab' : a≠b := fun e => H.ir (e ▸ ab)
  have bc' : b≠c := fun e => H.ir (e ▸ bc)
  have st : H.touches S T := by
    obtain ⟨u,s,v,t,e⟩ := q
    exact ⟨u,s,v,t,eq ▸ e⟩
  have ts : H.clique [S,T] := by
    have cl : H.clique [T] := by simp [clique,show H.cluster [T] from
      ⟨by simp [bT],by simp⟩]
    exact cl.cons bS (by
      simp only [List.forall_mem_singleton]
      exact ⟨fun u h => (es u h).2.2.2,st⟩)
  have v : H.clique [point c,S,T] := by
    apply ts.cons bC
    simp
    exact ⟨⟨awayPoint (fun u h => (es u h).2.2.1),touchHit eq sc⟩,
      awayPoint (fun u h => (et u h).2.2),touchHit eq tc⟩
  have w : H.clique [point b,point c,S,T] := by
    apply v.cons bb
    simp
    exact ⟨⟨pointApart bc',pointTouch bc⟩,
      ⟨awayPoint (fun u h => (es u h).2.1),touchHit eq sb⟩,
      awayPoint (fun u h => (et u h).2.1),touchHit eq tb⟩
  apply p.ban (L:=[point a,point b,point c,S,T]) _ rfl
  apply w.cons ba
  simp
  exact ⟨⟨pointApart ab',pointTouch ab⟩,⟨pointApart ac,pointTouch (H.sym ca)⟩,
    ⟨awayPoint (fun u h => (es u h).1),touchHit eq sa⟩,
    awayPoint (fun u h => (et u h).1),touchHit eq ta⟩
end
end Even.Host
