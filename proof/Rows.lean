import MatchBound

/- Cartesian products of classes and unique representation of unlabelled transversals. -/
namespace Even
open Classical
noncomputable section
def prepend (s : List Nat) (T : List (List Nat)) := s.flatMap (fun x => T.map (x :: ·))

theorem prependLen (s : List Nat) (T : List (List Nat)) :
    (prepend s T).length = s.length*T.length := by
  induction s with
  | nil => simp [prepend]
  | cons a s ih =>
    unfold prepend at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem prependNd {s : List Nat} {T : List (List Nat)} (sd : s.Nodup) (td : T.Nodup) :
    (prepend s T).Nodup := by
  induction s with
  | nil => simp [prepend]
  | cons a s ih =>
    obtain ⟨notin,sd'⟩ := List.nodup_cons.mp sd
    change ((T.map (a :: ·)) ++ prepend s T).Nodup
    apply List.nodup_append.mpr
    refine ⟨ndMap td (fun _ _ _ _ e => (List.cons.inj e).2),ih sd',?_⟩
    intro x hx y hy eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy'
    exact notin ((List.cons.inj eq).1.symm ▸ hb)

def productRows (f : Nat → List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | i::J => prepend (f i) (productRows f J)

theorem productLen (f : Nat → List Nat) (J : List Nat) :
    (productRows f J).length = (J.map (fun i => (f i).length)).prod := by
  induction J with
  | nil => rfl
  | cons i J ih => rw [productRows,prependLen,ih,List.map_cons,List.prod_cons]

theorem productNd {f : Nat → List Nat} {J : List Nat}
    (d : ∀ i ∈ J, (f i).Nodup) : (productRows f J).Nodup := by
  induction J with
  | nil => simp [productRows]
  | cons i J ih => exact prependNd (d i (by simp)) (ih (fun j h => d j (by simp [h])))

theorem rowCons {f : Nat → List Nat} {x i : Nat} {X J : List Nat} :
    x::X ∈ productRows f (i::J) ↔ x ∈ f i ∧ X ∈ productRows f J := by
  simp [productRows,prepend]

theorem rowExists {f : Nat → List Nat} {J : List Nat} {p : Nat → Prop}
    (ex : ∀ i ∈ J, ∃ x ∈ f i, p x) : ∃ X ∈ productRows f J, ∀ x ∈ X, p x := by
  induction J with
  | nil => exact ⟨[],by simp [productRows],by simp⟩
  | cons i J ih =>
    obtain ⟨x,hx,px⟩ := ex i (by simp)
    obtain ⟨X,hX,pX⟩ := ih (fun j hj => ex j (by simp [hj]))
    exact ⟨x::X,rowCons.mpr ⟨hx,hX⟩,fun z h => by
      rcases List.mem_cons.mp h with rfl|e
      · exact px
      · exact pX z e⟩

theorem rowFilter (f : Nat → List Nat) (p : Nat → Prop) (J X : List Nat) :
    X ∈ productRows (fun i => pick (f i) p) J ↔
    X ∈ productRows f J ∧ ∀ x ∈ X, p x := by
  induction J generalizing X with
  | nil => simp [productRows]; intro h; simp [h]
  | cons i J ih =>
    cases X with
    | nil => simp [productRows,prepend]
    | cons x X => rw [rowCons,rowCons,memPick,ih]; simp; grind

theorem mapDistinct {f : Nat → Nat} {X : List Nat} (nd : (X.map f).Nodup) :
    X.Nodup ∧ ∀ x ∈ X, ∀ y ∈ X, f x = f y → x=y := by
  induction X with
  | nil => simp
  | cons a X ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨nx,inj⟩ := ih nd.2
    have n : ∀ y ∈ X, f y ≠ f a := fun y hy he => nd.1 (List.mem_map.mpr ⟨y,hy,he⟩)
    refine ⟨List.nodup_cons.mpr ⟨fun ha => n a ha rfl,nx⟩,?_⟩
    intro x hx y hy e
    rcases List.mem_cons.mp hx with rfl|xh <;> rcases List.mem_cons.mp hy with rfl|yh
    · rfl
    · exact False.elim (n y yh e.symm)
    · exact False.elim (n x xh e)
    · exact inj x xh y yh e

theorem mappedEq {f : Nat → Nat} {X Y : List Nat}
    (eq : X.map f=Y.map f) (d : (Y.map f).Nodup) (sub : X ⊆ Y) : X=Y := by
  induction X generalizing Y with
  | nil => simpa using eq
  | cons x X ih =>
    cases Y with
    | nil => simp at eq
    | cons y Y =>
      have i := (mapDistinct d).2 x (sub (by simp)) y (by simp)
      simp only [List.map_cons,List.cons.injEq] at eq
      have xy := i eq.1
      subst y
      have n := (List.nodup_cons.mp (show (x::Y).Nodup from (mapDistinct d).1)).1
      have dx : ((x::X).map f).Nodup := by simpa [eq.2] using d
      have nx := (List.nodup_cons.mp (mapDistinct dx).1).1
      have sub' : X ⊆ Y := by
        intro z hz
        rcases List.mem_cons.mp (sub (show z ∈ x::X by simp [hz])) with e|e
        · exact False.elim (nx (e ▸ hz))
        · exact e
      exact congrArg (x :: ·) (ih eq.2 (List.nodup_cons.mp d).2 sub')

namespace Core
variable (G : Core) (V : List Nat)
def cell (i : Nat) := pick V (G.inClass i)
def sizes := G.U.map (fun i => (G.cell V i).length)
def rows := productRows (G.cell V) G.U
def rowSet (X : List Nat) := supp (G.U ++ X)
def rowSets := (G.rows V).map G.rowSet

theorem rowsLen : (G.rows V).length = (G.sizes V).prod := productLen _ _
theorem rowSetsLen : (G.rowSets V).length = (G.sizes V).prod := by
  rw [rowSets,List.length_map,rowsLen]

variable {G V} {C X : List Nat}

theorem rowShape {J : List Nat} (r : X ∈ productRows (G.cell V) J) :
    X.map G.label = J ∧ ∀ x ∈ X, x ∈ V ∧ x ∉ G.U := by
  induction J generalizing X with
  | nil =>
    have e : X=[] := by simpa [productRows] using r
    simp [e]
  | cons i J ih =>
    cases X with
    | nil => simp [productRows,prepend] at r
    | cons x X =>
      obtain ⟨h,g⟩ := rowCons.mp r
      obtain ⟨hx,nu,l⟩ := memPick.mp h
      obtain ⟨m,s⟩ := ih g
      refine ⟨by simp [m,l],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact ⟨hx,nu⟩
      · exact s y e

theorem rowNd (r : X ∈ G.rows V) : (X.map G.label).Nodup := by
  rw [(rowShape r).1]
  exact G.nd

theorem rowClass (r : X ∈ G.rows V) {x : Nat} (hx : x ∈ X) : G.classed x := by
  obtain ⟨m,s⟩ := rowShape r
  refine ⟨(s x hx).2,?_⟩
  rw [← m]
  exact List.mem_map_of_mem hx

theorem rowVertex (r : X ∈ G.rows V) {i : Nat} (hi : i ∈ G.U) :
    ∃ x ∈ X, G.label x=i := by
  rw [← (rowShape r).1] at hi
  exact List.mem_map.mp hi

theorem rowUnionNd (r : X ∈ G.rows V) : (G.U++X).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨G.nd,(mapDistinct (rowNd r)).1,
    fun a ha b hb e => (rowClass r hb).1 (e ▸ ha)⟩

theorem rowUnionLen (r : X ∈ G.rows V) : (G.U++X).length = 2*G.U.length := by
  have m := congrArg List.length (rowShape r).1
  rw [List.length_map] at m
  rw [List.length_append,m,Nat.two_mul]

theorem rowUnique {Y : List Nat} (r : X ∈ G.rows V) (s : Y ∈ G.rows V)
    (e : G.rowSet X=G.rowSet Y) : X=Y := by
  apply mappedEq ((rowShape r).1.trans (rowShape s).1.symm) (rowNd s)
  intro x hx
  have a : G.rowSet X x := List.mem_append_right _ hx
  rw [e] at a
  exact (List.mem_append.mp a).resolve_left (rowClass r hx).1

theorem rowsNd (G : Core) (v : V.Nodup) : (G.rows V).Nodup :=
  productNd fun _ _ => ndPick _ v

theorem rowSetsNd (G : Core) (v : V.Nodup) : (G.rowSets V).Nodup :=
  ndMap (G.rowsNd v) fun _ r _ s => rowUnique r s

theorem rowTrans (r : X ∈ G.rows V) : G.transv (G.U++X) := by
  refine ⟨fun {_} hu => List.mem_append_left _ hu,?_⟩
  intro i hi
  obtain ⟨x,hx,m⟩ := rowVertex r hi
  exact ⟨x,List.mem_append_right _ hx,(rowClass r hx).1,m⟩

theorem Cycle.rowOf (c : G.Cycle C) (sub : C ⊆ V) (t : G.transv C) :
    ∃ X ∈ G.rows V, supp C = G.rowSet X := by
  have hit : ∀ i ∈ G.U, ∃ x ∈ G.cell V i, x ∈ C := by
    intro i hi
    obtain ⟨x,hx,nu,l⟩ := t.2 i hi
    exact ⟨x,memPick.mpr ⟨sub hx,nu,l⟩,hx⟩
  obtain ⟨X,r,s⟩ := rowExists hit
  have h : G.U++X ⊆ C := by
    intro x hx
    rcases List.mem_append.mp hx with j|j
    · exact t.1 j
    · exact s x j
  have e := full (rowUnionNd r) h (by rw [rowUnionLen r,c.len]; omega)
  exact ⟨X,r,funext fun x => propext ⟨fun j => e j,fun j => h j⟩⟩
end Core
end
end Even
