import Stability
/- Concrete examples. The hubs are 0,...,k−1. Vertex k(j+1)+i is the j-th
member of class i. An optional edge joins the first vertices of classes 0 and 1. -/
namespace Even.Bands
open Classical
noncomputable section

def succK (k i : Nat) := if i+1<k then i+1 else 0
def prevK (k i : Nat) := if i=0 then k-1 else i-1

def circle (k : Nat) (k3 : 3≤k) : Order k where
  U := List.range k
  nd := List.nodup_range
  len := List.length_range
  nxt := succK k
  prv := prevK k
  step := by
    intro x hx
    simp only [List.mem_range,succK] at *
    split <;> omega
  move := by
    intro x hx
    simp only [List.mem_range,succK] at *
    split <;> omega
  noDigon := by
    intro x hx
    simp only [List.mem_range,succK] at *
    split <;> split <;> omega
  back := by
    intro x hx
    simp only [List.mem_range,prevK] at *
    split <;> omega
  invert := by
    intro x hx
    simp only [List.mem_range,succK,prevK] at *
    split <;> split <;> omega
  inverse := by
    intro x hx
    simp only [List.mem_range,succK,prevK] at *
    split <;> split <;> omega
  orbit := by
    intro p start step
    obtain ⟨x,hx,px⟩ := start
    simp only [List.mem_range] at hx step ⊢
    have walk : ∀ i, p i → ∀ d, i+d<k → p (i+d) := by
      intro i h d
      induction d with
      | zero => exact fun _ => h
      | succ d ih =>
        intro l
        have fg := step _ (by omega : i+d<k) (ih (by omega))
        unfold succK at fg
        rw [ite_eq_left (show i+d+1<k by omega)] at fg
        exact fg
    have top : p (k-1) := by
      have e := walk x px (k-1-x) (by omega)
      rw [show x+(k-1-x)=k-1 by omega] at e
      exact e
    have zero := step (k-1) (by omega) top
    unfold succK at zero
    rw [ite_eq_right (by omega)] at zero
    intro i hi
    simpa using walk 0 zero i (by omega)

def block (a : List Nat) (i : Nat) :=
  (List.range (a[i]?.getD 0)).map (fun j => a.length*(j+1)+i)
def vertices (a : List Nat) :=
  List.range a.length ++ (List.range a.length).flatMap (block a)

variable {a : List Nat} {i x y : Nat}

theorem blockProp (hi : i<a.length) (hx : x∈block a i) :
    a.length≤x ∧ x%a.length=i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  rw [Nat.mul_succ]
  omega

theorem blockNd (hi : i<a.length) : (block a i).Nodup := by
  apply ndMap List.nodup_range
  intro x _ y _ e
  have j : a.length*(x+1)=a.length*(y+1) := Nat.add_right_cancel e
  exact Nat.succ.inj (Nat.mul_left_cancel (by omega) j)

theorem flatNd {J : List Nat} (nd : J.Nodup) (s : J ⊆ List.range a.length) :
    (J.flatMap (block a)).Nodup := by
  induction J with
  | nil => simp
  | cons i J ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have hi := List.mem_range.mp (s (by simp : i∈i::J))
    have sub : J ⊆ List.range a.length := fun {_} h => s (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨blockNd hi,ih d sub,?_⟩
    intro x hx y hy e
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hy
    have a1 := (blockProp hi hx).2
    have a2 := (blockProp (List.mem_range.mp (sub hj)) hb).2
    subst y
    exact n ((a2.symm.trans a1) ▸ hj)

theorem vertexNd (a : List Nat) : (vertices a).Nodup := by
  rw [vertices,List.nodup_append]
  refine ⟨List.nodup_range,flatNd List.nodup_range (fun {_} h => h),?_⟩
  intro x hx y hy e
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hy
  have q := (blockProp (List.mem_range.mp hi) m).1
  have j := List.mem_range.mp hx
  omega

theorem blockSize (a : List Nat) :
    (List.range a.length).map (fun i => (block a i).length) = a := by
  apply List.ext_getElem (by simp)
  intro i hi h
  rw [List.getElem_map,List.getElem_range]
  simp [block,List.getElem?_eq_getElem h]

theorem sizeV (a : List Nat) : (vertices a).length = a.length+a.sum := by
  rw [vertices,List.length_append,List.length_flatMap,blockSize,List.length_range]

theorem blockIn (hi : i<a.length) (hx : x∈block a i) : x∈vertices a :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hx⟩)

theorem findBlock (hx : x∈vertices a) (nx : a.length≤x) : x∈block a (x%a.length) := by
  rcases List.mem_append.mp hx with r|r
  · exact False.elim (Nat.not_lt.mpr nx (List.mem_range.mp r))
  obtain ⟨j,hj,g⟩ := List.mem_flatMap.mp r
  rw [(blockProp (List.mem_range.mp hj) g).2]
  exact g

theorem firstVertex (hi : i<a.length) (pos : positive a) : a.length+i∈block a i := by
  apply List.mem_map.mpr
  refine ⟨0,?_,by simp⟩
  rw [List.mem_range,List.getElem?_eq_getElem hi]
  exact pos _ (List.mem_iff_getElem.mpr ⟨i,hi,rfl⟩)

def spoke (k x u : Nat) :=
  k≤x ∧ u<k ∧ (u=x%k ∨ u=succK k (x%k))
def mark (k x y : Nat) := (x=k ∧ y=k+1) ∨ (x=k+1 ∧ y=k)
def edges (a : List Nat) (extra : Bool) (x y : Nat) :=
  x∈vertices a ∧ y∈vertices a ∧
    (spoke a.length x y ∨ spoke a.length y x ∨ (extra=true ∧ mark a.length x y))

def graph (a : List Nat) (extra : Bool) : Host where
  V := vertices a
  nd := vertexNd a
  adj := edges a extra
  sym := by
    intro x y e
    obtain ⟨hx,hy,h⟩ := e
    refine ⟨hy,hx,?_⟩
    rcases h with j|j|⟨j,q⟩
    · exact Or.inr (Or.inl j)
    · exact Or.inl j
    · exact Or.inr (Or.inr ⟨j,by unfold mark at *; omega⟩)
  ir := by
    intro x h
    rcases h.2.2 with ⟨a,b,_⟩|⟨a,b,_⟩|⟨_,j⟩
    · omega
    · omega
    · unfold mark at j; omega
  closed := fun _ _ h => h.1

def G (a : List Nat) (e : Bool) (h : 3≤a.length) :=
  (circle a.length h).toCore (graph a e) h

variable {e : Bool} {h : 3≤a.length}

theorem labelled (a : List Nat) (e : Bool) (h : 3≤a.length) :
    (graph a e).labels a.length (G a e h) :=
  (circle a.length h).labelling (graph a e) h (fun {_} hx => List.mem_append_left _ hx)

theorem tagMod (h : 3≤a.length) (e : Bool) (hx : x∈vertices a) (nx : a.length≤x) :
    (G a e h).label x = x%a.length := by
  apply ((circle a.length h).tagIff (graph a e)
    (i:=x%a.length) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))).mpr
  intro u hu
  have us := List.mem_range.mp hu
  change edges a e x u ↔ u=x%a.length ∨ u=succK a.length (x%a.length)
  constructor
  · intro t
    rcases t.2.2 with j|j|j
    · exact j.2.2
    · have q := j.1; omega
    · have q := j.2; unfold mark at q; omega
  · exact fun j => ⟨hx,List.mem_append_left _ hu,Or.inl ⟨nx,us,j⟩⟩

theorem independent (a : List Nat) (e : Bool) (h : 3≤a.length) :
    (G a e h).independent := by
  intro x hx y hy edge
  have a1 := List.mem_range.mp hx
  have b1 := List.mem_range.mp hy
  rcases edge.2.2 with j|j|j
  · have g := j.1; omega
  · have g := j.1; omega
  · have g := j.2; unfold mark at g; omega

theorem plain (a : List Nat) (e : Bool) (h : 3≤a.length) :
    (G a e h).plain (vertices a) := by
  intro x hx no
  have n : a.length≤x := Nat.le_of_not_lt (fun g => no (List.mem_range.mpr g))
  rw [tagMod h e hx n]
  exact List.mem_range.mpr (Nat.mod_lt _ (by omega))

theorem cells (h : 3≤a.length) (e : Bool) (hi : i<a.length) :
    ((G a e h).cell (vertices a) i).Perm (block a i) := by
  apply (List.perm_ext_iff_of_nodup (ndPick _ (vertexNd a)) (blockNd hi)).mpr
  intro x
  rw [memPick]
  constructor
  · rintro ⟨hx,no,g⟩
    have nx : a.length≤x := Nat.le_of_not_lt (fun t => no (List.mem_range.mpr t))
    rw [tagMod h e hx nx] at g
    rw [←g]
    exact findBlock hx nx
  · intro hx
    obtain ⟨nx,m⟩ := blockProp hi hx
    have j := blockIn hi hx
    exact ⟨j,fun g => Nat.not_lt.mpr nx (List.mem_range.mp g),(tagMod h e j nx).trans m⟩

theorem sizes (a : List Nat) (e : Bool) (h : 3≤a.length) :
    (G a e h).sizes (vertices a)=a := by
  have j : (G a e h).sizes (vertices a) =
      (List.range a.length).map (fun i => (block a i).length) := by
    apply List.map_inj_left.mpr
    exact fun i hi => (cells h e (List.mem_range.mp hi)).length_eq
  exact j.trans (blockSize a)

theorem marked {x y : Nat} (nx : x∉(G a e h).U) (ny : y∉(G a e h).U)
    (edge : (G a e h).adj x y) : e=true ∧ mark a.length x y := by
  rcases edge.2.2 with j|j|j
  · exact False.elim (ny (List.mem_range.mpr j.2.1))
  · exact False.elim (nx (List.mem_range.mpr j.2.1))
  · exact j

theorem separate {x y : Nat} (h : 3≤a.length) (e : Bool)
    (xv : x∈vertices a) (yv : y∈vertices a) (m : mark a.length x y) :
    (G a e h).label x ≠ (G a e h).label y := by
  unfold mark at m
  rw [tagMod h e xv (by omega),tagMod h e yv (by omega)]
  have j : (a.length+1)%a.length=1 := by
    rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<a.length)]
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [j]

theorem linear (a : List Nat) (e : Bool) (h : 3≤a.length) :
    (G a e h).linear (vertices a) := by
  intro i _
  have no : ∀ x∈(G a e h).cell (vertices a) i,
      ∀ y∈(G a e h).cell (vertices a) i, ¬(G a e h).adj x y := by
    intro x hx y hy ed
    obtain ⟨xv,xu,xl⟩ := memPick.mp hx
    obtain ⟨yv,yu,yl⟩ := memPick.mp hy
    exact separate h e xv yv (marked xu yu ed).2 (xl.trans yl.symm)
  have zero : ∀ V : List Nat, V ⊆ (G a e h).cell (vertices a) i →
      ∀ x∈V, pick V ((G a e h).adj x)=[] := by
    intro V s x hx
    apply List.filter_eq_nil_iff.mpr
    exact fun y hy => fun got => no x (s hx) y (s hy) (of_decide_eq_true got)
  constructor
  · intro x hx
    unfold Core.caught
    rw [zero _ (fun {_} z => z) x hx]
    simp
  · intro V s _ ne
    cases V with
    | nil => contradiction
    | cons x t =>
      refine ⟨x,by simp,?_⟩
      unfold Core.into
      rw [zero _ s x (by simp)]
      simp

theorem filled (h : 3≤a.length) (e : Bool) (pa : positive a) :
    (G a e h).filled (vertices a) := by
  apply Core.filledFrom (m:=1) (by decide)
  rw [sizes]
  exact pa

theorem sole (h : 3≤a.length) (pa : positive a) :
    (G a true h).sole (vertices a) a.length (a.length+1) := by
  have x : a.length∈vertices a :=
    blockIn (i:=0) (by omega) (firstVertex (by omega) pa)
  have y : a.length+1∈vertices a :=
    blockIn (i:=1) (by omega) (firstVertex (by omega) pa)
  have xh : a.length ∉ (G a true h).U := fun z => Nat.lt_irrefl _ (List.mem_range.mp z)
  have yh : a.length+1 ∉ (G a true h).U := fun z => by
    have q : a.length+1 < a.length := List.mem_range.mp z
    omega
  have t : mark a.length a.length (a.length+1) := Or.inl ⟨rfl,rfl⟩
  have ed : (G a true h).adj a.length (a.length+1) :=
    ⟨x,y,Or.inr (Or.inr ⟨rfl,t⟩)⟩
  exact ⟨x,y,⟨⟨xh,plain a true h _ x xh⟩,⟨yh,plain a true h _ y yh⟩,
    ed,separate h true x y t⟩,fun _ _ _ _ q => (marked q.1.1 q.2.1.1 q.2.2.1).2⟩

theorem firstSizes {p : Profile} (h : 3≤p.parts.length) :
    let G' := G p.parts true h
    let V := vertices p.parts
    p.topPair (G'.cell V (G'.label p.parts.length)).length
      (G'.cell V (G'.label (p.parts.length+1))).length := by
  have edge := sole h p.pos
  have id : (p.parts.length+1)%p.parts.length=1 := by
    rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<p.parts.length)]
  dsimp only
  rw [tagMod h true edge.1 (by omega),tagMod h true edge.2.1 (by omega),
    Nat.mod_self,id,(cells h true (i:=0) (by omega)).length_eq,
    (cells h true (i:=1) (by omega)).length_eq]
  exact Or.inl ⟨by simp [block,Profile.parts],by simp [block,Profile.parts]⟩

theorem bestExample (p : Profile) (h : 3≤p.parts.length) :
    (graph p.parts false).best p.parts.length p := by
  refine ⟨G p.parts false h,labelled _ _ h,filled h false p.pos,linear _ _ _,
    plain _ _ _,independent _ _ _,?_,?_⟩
  · intro x _ y _ q
    have z := marked q.1.1 q.2.1.1 q.2.2.1
    exact Bool.false_ne_true z.1
  · change ((G p.parts false h).sizes (vertices p.parts)).Perm p.parts
    rw [sizes]

theorem secondExample (p : Profile) (h : 3≤p.parts.length) :
    (graph p.parts true).second p.parts.length p := by
  refine ⟨G p.parts true h,labelled _ _ h,filled h true p.pos,linear _ _ _,
    plain _ _ _,independent _ _ _,Or.inr ⟨?_,_,_,sole h p.pos,firstSizes h⟩⟩
  change ((G p.parts true h).sizes (vertices p.parts)).Perm p.parts
  rw [sizes]
end
end Even.Bands
