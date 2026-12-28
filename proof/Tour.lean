import Rows
import SingleCross

/- Chord-free transversals produce induced cycles. The reachability hypothesis states
   that the cyclic successor of the hub labels has just one orbit. -/
namespace Even.Core
open Classical
noncomputable section
structure Tour (G : Core) : Prop where
  inverse : ∀ i ∈ G.U, G.prv (G.nxt i)=i
  orbit : ∀ p : Nat → Prop, (∃ x ∈ G.U, p x) →
    (∀ i ∈ G.U, p i → p (G.nxt i)) → ∀ i ∈ G.U, p i

def clean (G : Core) (X : List Nat) := ∀ x ∈ X, ∀ y ∈ X, ¬G.adj x y
def noCross (G : Core) (V : List Nat) := ∀ x ∈ V, ∀ y ∈ V, ¬G.cross x y
variable {G : Core} {V X C : List Nat}

theorem uniqueInRow (r : X ∈ G.rows V) {x y : Nat} (hx : x∈X) (hy : y∈X)
    (eq : G.label x=G.label y) : x=y := (mapDistinct (rowNd r)).2 x hx y hy eq

theorem crossInRow (r : X ∈ G.rows V) {x y : Nat} (hx : x∈X) (hy : y∈X)
    (e : G.adj x y) : G.cross x y :=
  ⟨rowClass r hx,rowClass r hy,e,fun h => G.ir ((uniqueInRow r hx hy h) ▸ e)⟩

theorem cleanIfNone (r : X ∈ G.rows V) (n : G.noCross V) : G.clean X :=
  fun x hx y hy e => n x ((rowShape r).2 x hx).1 y ((rowShape r).2 y hy).1 (crossInRow r hx hy e)

theorem cleanIfOne (r : X ∈ G.rows V) {a b : Nat} (lim : G.limited V a b)
    (avoid : ¬(a ∈ X ∧ b ∈ X)) : G.clean X := by
  intro x hx y hy e
  have j := lim x ((rowShape r).2 x hx).1 y ((rowShape r).2 y hy).1 (crossInRow r hx hy e)
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact avoid ⟨hx,hy⟩
  · exact avoid ⟨hy,hx⟩

theorem Cycle.noHubEdge (c : G.Cycle C) (t : G.transv C) : G.independent := by
  intro u hu v hv e
  obtain ⟨x,hx,xu,lx⟩ := t.2 u hu
  obtain ⟨y,hy,yu,ly⟩ := t.2 (G.prv u) (G.back hu)
  have ne : x≠y := by
    intro g
    subst y
    exact G.turn hu (ly.symm.trans lx)
  have ex : G.adj x u := ((G.exactPair xu hu).mp lx u hu).mpr (Or.inl rfl)
  have ey : G.adj y u :=
    ((G.exactPair yu (G.back hu)).mp ly u hu).mpr (Or.inr (G.invert hu).symm)
  rcases c.sat (t.1 hu) hx hy ne (G.sym ex) (G.sym ey) (t.1 hv) e with j|j
  · exact xu (j ▸ hv)
  · exact yu (j ▸ hv)

theorem Cycle.noSelectedCross (c : G.Cycle C) (t : G.transv C) {x y : Nat}
    (hx : x ∈ C) (hy : y ∈ C) (e : G.cross x y) : False :=
  e.2.1.1 (c.ordinarySat hx ⟨e.1,t.1 e.1.2,t.1 (G.step e.1.2)⟩ hy e.2.2.1)

theorem pairingPerm (G : Core) (X : List Nat) :
    (X.map G.label ++ X).Perm (ends (X.map (fun x => (G.label x,x)))) := by
  induction X with
  | nil => exact List.Perm.refl _
  | cons x X ih =>
    simp only [List.map_cons,List.cons_append,ends]
    exact (List.perm_middle.trans (ih.cons x)).cons (G.label x)

theorem rowDegree (tour : G.Tour) (I : G.independent) (r : X ∈ G.rows V) (cl : G.clean X) :
    ∀ x ∈ G.U++X, ∃ y ∈ G.U++X, ∃ z ∈ G.U++X, y≠z ∧
      ∀ v ∈ G.U++X, G.adj x v ↔ v=y ∨ v=z := by
  intro x hx
  rcases List.mem_append.mp hx with u|w
  · obtain ⟨y,hy,ly⟩ := rowVertex r u
    obtain ⟨z,hz,lz⟩ := rowVertex r (G.back u)
    have ne : y≠z := by
      intro e
      subst z
      exact G.turn u (lz.symm.trans ly)
    refine ⟨y,List.mem_append_right _ hy,z,List.mem_append_right _ hz,ne,?_⟩
    intro v hv
    constructor
    · intro e
      rcases List.mem_append.mp hv with hu|hw
      · exact False.elim (I x u v hu e)
      · have m := rowClass r hw
        rcases (support m u).mp (G.sym e) with j|j
        · exact Or.inl (uniqueInRow r hw hy (j.symm.trans ly.symm))
        · have a := congrArg G.prv j
          rw [tour.inverse _ m.2] at a
          exact Or.inr (uniqueInRow r hw hz (a.symm.trans lz.symm))
    · rintro (rfl|rfl)
      · exact G.sym ((support (rowClass r hy) u).mpr (Or.inl ly.symm))
      · exact G.sym ((support (rowClass r hz) u).mpr
          (Or.inr (by rw [lz,G.invert u])))
  · have m := rowClass r w
    refine ⟨G.label x,List.mem_append_left _ m.2,G.nxt (G.label x),
      List.mem_append_left _ (G.step m.2),(G.move m.2).symm,?_⟩
    intro v hv
    constructor
    · intro e
      rcases List.mem_append.mp hv with hu|hw
      · exact (support m hu).mp e
      · exact False.elim (cl x w v hw e)
    · rintro (rfl|rfl)
      · exact left m
      · exact right m

theorem rowCycle (tour : G.Tour) (I : G.independent) (r : X ∈ G.rows V) (cl : G.clean X) :
    G.Cycle (G.U++X) := by
  refine ⟨rowUnionNd r,rowUnionLen r,rowDegree tour I r cl,?_,?_⟩
  · intro p start step
    obtain ⟨x,hx,xp⟩ := start
    have init : ∃ u ∈ G.U, p u := by
      rcases List.mem_append.mp hx with u|v
      · exact ⟨x,u,xp⟩
      · have m := rowClass r v
        exact ⟨G.label x,m.2,step x hx xp _ (List.mem_append_left _ m.2) (left m)⟩
    have hubs : ∀ i ∈ G.U, p i := by
      refine tour.orbit p init ?_
      intro i hi pi
      obtain ⟨a,ha,la⟩ := rowVertex r hi
      have m := rowClass r ha
      have ai := left m
      have aj := right m
      rw [la] at ai aj
      have ap := step _ (List.mem_append_left _ hi) pi a (List.mem_append_right _ ha) (G.sym ai)
      exact step a (List.mem_append_right _ ha) ap _ (List.mem_append_left _ (G.step hi)) aj
    intro y hy
    rcases List.mem_append.mp hy with u|w
    · exact hubs y u
    · have m := rowClass r w
      exact step _ (List.mem_append_left _ m.2) (hubs _ m.2) y hy (G.sym (left m))
  · refine ⟨X.map (fun x => (G.label x,x)),?_,?_⟩
    · have h := pairingPerm G X
      rw [(rowShape r).1] at h
      exact h
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact G.sym (left (rowClass r hx))

theorem trTransfer {D : List Nat} (t : G.transv C) (e : supp C=supp D) : G.transv D := by
  have h : C ⊆ D := by
    intro x hx
    exact (show x∈C ↔ x∈D from Iff.of_eq (congrFun e x)).mp hx
  refine ⟨fun {_} hu => h (t.1 hu),?_⟩
  intro i hi
  obtain ⟨x,hx,n,l⟩ := t.2 i hi
  exact ⟨x,h hx,n,l⟩
end
end Even.Core
