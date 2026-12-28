import Atoms
namespace Even.Host
open Classical
noncomputable section


/- Contract low positions to edge identifiers. The reconstruction recovers
the full vertex set from its low positions only. Consequently there is no
factor for cyclic order, reversal or a chosen perfect matching. -/
variable {H : Host} {R k : Nat} {C D : List Nat}

namespace regular
variable (t : H.regular R k C)
include t

theorem allLow {v : Nat} (vh : v∈high (H.big R) C) :
    pick C (H.adj v) ⊆ low (H.big R) C := by
  let B := low (H.big R) C
  let S := pick B (fun e => H.adj e v)
  have sub : S ⊆ pick C (H.adj v) := by
    intro e he
    obtain ⟨b,a⟩ := memPick.mp he
    exact memPick.mpr ⟨(memPick.mp b).1,H.sym a⟩
  obtain ⟨a,ac,b,bc,n,r⟩ := t.c.two v (memPick.mp vh).1
  have l : (pick C (H.adj v)).length ≤ S.length := by
    rw [pickTwo t.c.nd ac bc n r]
    exact Nat.le_of_eq (t.alternate.2.2.2 v vh).symm
  exact fun _ h => (memPick.mp (full (ndPick _ (ndPick _ t.c.nd)) sub l h)).1

theorem exact {e : Nat} (he : e∈low (H.big R) C) :
    e∈(H.network R).A ∧ ∀ v∈H.big R, H.adj e v → v∈high (H.big R) C := by
  obtain ⟨ec,ex⟩ := memPick.mp he
  obtain ⟨a,ac,b,bc,n,j⟩ := t.c.two e ec
  have ea := (j a ac).mpr (Or.inl rfl)
  have eb := (j b bc).mpr (Or.inr rfl)
  have h := t.otherHigh he ac ea
  have i := t.otherHigh he bc eb
  have ax := (memPick.mp h).2
  have bx := (memPick.mp i).2
  have fresh := (memPick.mp (t.alternate.2.2.1 he)).2
  have u := twoInX (t.sub ec) fresh ax bx n ea eb
  refine ⟨memPick.mpr ⟨t.sub ec,ex,a,ax,b,bx,n,u⟩,?_⟩
  intro v hv edge
  rcases (u v hv).mp edge with rfl|rfl
  · exact h
  · exact i

theorem linked (p : Nat → Prop) (has : ∃ x∈high (H.big R) C, p x)
    (step : ∀ x∈high (H.big R) C, p x → ∀ e∈low (H.big R) C, H.adj e x →
      ∀ y∈high (H.big R) C, H.adj e y → p y) :
    ∀ x∈high (H.big R) C, p x := by
  let Y := high (H.big R) C
  let B := low (H.big R) C
  let q := fun z => (z∈Y ∧ p z) ∨ (z∈B ∧ ∀ y∈Y, H.adj z y → p y)
  obtain ⟨x,hx,px⟩ := has
  have reach : ∀ z∈C, q z := by
    apply t.c.connected q ⟨x,(memPick.mp hx).1,Or.inl ⟨hx,px⟩⟩
    intro u _ s v hv e
    rcases s with ⟨uy,up⟩|⟨ub,close⟩
    · have a := t.allLow uy (memPick.mpr ⟨hv,e⟩)
      exact Or.inr ⟨a,step _ uy up _ a (H.sym e)⟩
    · have a := t.otherHigh ub hv e
      exact Or.inl ⟨a,close v a e⟩
  intro z hz
  rcases reach z (memPick.mp hz).1 with j|j
  · exact j.2
  · exact False.elim ((memPick.mp j.1).2 (memPick.mp hz).2)

theorem ring : (H.network R).ring k (low (H.big R) C) (high (H.big R) C) := by
  exact ⟨fun _ h => (t.exact h).1,fun _ h => (memPick.mp h).2,
    ndPick _ t.c.nd,ndPick _ t.c.nd,t.alternate.1,t.alternate.2.1,
    fun _ h => (t.exact h).2,t.alternate.2.2.2,t.linked⟩

theorem recover (d : H.regular R k D) (eq : supp (low (H.big R) C)=supp (low (H.big R) D)) :
    C⊆D := by
  have b : low (H.big R) C ⊆ low (H.big R) D :=
    fun {x} h => (Iff.of_eq (congrFun eq x)).mp h
  intro v vc
  by_cases vx : v∈H.big R
  · obtain ⟨a,ac,_,_,_,j⟩ := t.c.two _ vc
    have edge := (j a ac).mpr (Or.inl rfl)
    have e := b (t.allLow (v:=v) (memPick.mpr ⟨vc,vx⟩) (memPick.mpr ⟨ac,edge⟩))
    exact (memPick.mp ((d.exact e).2 v vx (H.sym edge))).1
  · exact (memPick.mp (b (memPick.mpr ⟨vc,vx⟩))).1

end regular

def good (H : Host) (k R : Nat) :=
  pick (H.cycles k) (fun C => ¬H.cheap R C ∧ ¬H.rare (H.big R) k C)
def selected (H : Host) (k R : Nat) := (H.good k R).map (low (H.big R))

theorem goodIs (h : C∈H.good k R) : H.regular R k C := by
  obtain ⟨m,a,b⟩ := memPick.mp h
  obtain ⟨j,c⟩ := memPick.mp m
  exact ⟨powerSub j,c,a,b⟩

theorem selectedPacking (H : Host) (k R : Nat) :
    (H.network R).packing k (H.selected k R) := by
  constructor
  · unfold distinctSets selected
    rw [List.map_map]
    have d : distinctSets (H.good k R) :=
      Core.subCatalog (Core.subCatalog (powerSupports H.nd))
    unfold distinctSets List.Nodup at *
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp d).imp_of_mem
    intro C D hc hd ne eq
    have c := goodIs hc
    have z := goodIs hd
    apply ne
    funext x
    exact propext ⟨fun h => c.recover z eq h,fun h => z.recover c eq.symm h⟩
  · intro B h
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp h
    exact ⟨_,(goodIs hc).ring⟩

theorem sparse.reduce (s : H.sparse) (pos : 0<H.V.length) (rp : 0<R) (k : Nat) :
    H.value k ≤ (H.selected k R).length + H.V.length/R * lowCost k * H.V.length^(k-1)
      + rareCost k R * H.V.length^(k-1) := by
  let V := H.cycles k
  let p := H.cheap R
  let q := H.rare (H.big R) k
  have l : ∀ C∈V, 1 ≤ one (¬p C ∧ ¬q C) + one (p C) + one (q C) := by
    intro C _
    by_cases a : p C <;> by_cases b : q C <;> simp [one,a,b]
  have g := totalMono (f:=fun _ => 1) l
  rw [totalConst,Nat.one_mul,totalAdd,totalAdd,totalPick,totalPick,totalPick] at g
  unfold selected
  rw [List.length_map]
  exact Nat.le_trans g (Nat.add_le_add
    (Nat.add_le_add_left (s.cheapCount rp k) _) (s.rareCount pos k R))
end
end Even.Host
