import HostCycle
/- Canonical enumeration of induced cycles and equivalence with the
   hub-labelled representation used by the counting argument. -/
namespace Even
open Classical
noncomputable section
namespace Host
variable (H : Host) (k : Nat)
def cycles := pick (powers H.V) (H.cycle k)
def value := (H.cycles k).length

/-- A core is only a labelling of the same host. It makes no assumptions
about balance, leftover size, planarity, or independence of the hubs. -/
structure labels (G : Core) : Prop where
  adj : G.adj=H.adj
  len : G.U.length=k
  inside : G.U ⊆ H.V
  tour : G.Tour

variable {H k} {G : Core} {C D : List Nat}
theorem cycle.transfer (c : H.cycle k C) (p : C.Perm D) : H.cycle k D := by
  have s := p.subset
  have t := p.symm.subset
  refine ⟨p.nodup c.nd,p.length_eq.symm.trans c.len,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,n,f⟩ := c.two x (t hx)
    exact ⟨y,s hy,z,s hz,n,fun a ha => f a (t ha)⟩
  · intro a h step y hy
    obtain ⟨x,hx,b⟩ := h
    exact c.connected a ⟨x,t hx,b⟩ (fun u hu pu v hv => step u (s hu) pu v (s hv)) y (t hy)

theorem labels.equivalent (r : H.labels k G) : G.Cycle C ↔ H.cycle k C := by
  have e := r.adj
  have l := r.len
  constructor
  · intro c
    exact ⟨c.nd,c.len.trans (by rw [l]),by rw [←e]; exact c.two,
      by rw [←e]; exact c.connected⟩
  · intro c
    exact ⟨c.nd,c.len.trans (by rw [l]),by rw [e]; exact c.two,
      by rw [e]; exact c.connected,by rw [e]; exact c.pairing⟩

theorem labels.census (r : H.labels k G) (lin : G.linear H.V) :
    G.Census H.V (H.cycles k) := by
  have ok : ∀ C ∈ H.cycles k, C ⊆ H.V ∧ G.Cycle C := by
    intro S hs
    obtain ⟨h,c⟩ := memPick.mp hs
    exact ⟨powerSub h,r.equivalent.mpr c⟩
  refine ⟨H.nd,r.inside,r.tour,Core.subCatalog (powerSupports H.nd),ok,?_,
    fun _ h => lin.mixed (ok _ h).1 (ok _ h).2⟩
  intro S sub sc
  have p : S.Perm (pick H.V (supp S)) := by
    apply (List.perm_ext_iff_of_nodup sc.nd (ndPick _ H.nd)).mpr
    intro x
    exact ⟨fun h => memPick.mpr ⟨sub h,h⟩,fun h => (memPick.mp h).2⟩
  exact ⟨_,memPick.mpr ⟨powerPick H.V _,(r.equivalent.mp sc).transfer p⟩,
    funext fun _ => propext p.mem_iff⟩

/-- Standard consequences of planarity, stated for every choice of core labels. -/
def sparse (H : Host) := ∀ G : Core, G.adj=H.adj →
  G.noShortMinor ∧ G.noFive ∧ G.edgeBudget H.V

def realizes (H : Host) (k : Nat) (P : Core → Prop) :=
  ∃ G : Core, H.labels k G ∧ G.filled H.V ∧ G.linear H.V ∧ P G

def best (H : Host) (k : Nat) (p : Profile) := H.realizes k (fun G => G.bestCase H.V p)
def second (H : Host) (k : Nat) (p : Profile) := H.realizes k (fun G => G.runnerCase H.V p)

theorem attainsBest {p : Profile} (r : H.best k p) : H.value k=p.best := by
  obtain ⟨_,e,_,l,b⟩ := r
  exact (e.census l).optimumCount b

theorem attainsSecond {p : Profile} (r : H.second k p) : H.value k+p.gap=p.best := by
  obtain ⟨_,e,_,l,b⟩ := r
  exact (e.census l).secondCount b
end Host
end
end Even

