import Quantitative

/- Applications of the K_{3,3} minor obstruction. Each contracted branch here is
   a singleton or one edge. -/
namespace Even.Core
open Classical
noncomputable section

def apart (e f : Edge) := e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2
def focuses (G : Core) (e : Edge) (u : Nat) :=
  e.1 ≠ u ∧ e.2 ≠ u ∧ (G.adj e.1 u ∨ G.adj e.2 u)
def fork (G : Core) (a b c : Nat) (e : Edge) :=
  (e.1=e.2 ∨ G.adj e.1 e.2) ∧ G.focuses e a ∧ G.focuses e b ∧ G.focuses e c

/-- No K_{3,3} minor having three singleton centers and opposite branches of size ≤ 2. -/
def noShortMinor (G : Core) :=
  ∀ a b c, a≠b → a≠c → b≠c → ∀ e f g,
    G.fork a b c e → G.fork a b c f → G.fork a b c g →
    apart e f → apart e g → apart f g → False

def caught (G : Core) (V : List Nat) (i x : Nat) := pick (G.cell V i) (G.adj x)
def links (G : Core) (V : List Nat) (i j x y : Nat) :=
  x∈G.cell V i ∧ y∈G.cell V j ∧ G.adj x y
def starts (G : Core) (V : List Nat) (i j : Nat) :=
  pick (G.cell V i) (fun x => i≠j ∧ ∃ y ∈ G.cell V j, G.adj x y)

variable {G : Core} {V : List Nat} {i j x y : Nat}
theorem noShortMinor.perClass (small : G.noShortMinor) (d : V.Nodup) (hi : i ∈ G.U)
    (nx : x ∉ G.U) : (G.caught V i x).length ≤ 2 := by
  have nd : (G.caught V i x).Nodup := ndPick _ (ndPick _ d)
  have valid : ∀ y ∈ G.caught V i x, G.fork x i (G.nxt i) (y,y) := by
    intro y hy
    obtain ⟨yc,e⟩ := memPick.mp hy
    obtain ⟨_,nu,l⟩ := memPick.mp yc
    have n : y≠x := fun g => G.ir (g ▸ e)
    have ni : y≠i := fun g => nu (g.symm ▸ hi)
    have nn : y≠G.nxt i := fun g => nu (g.symm ▸ G.step hi)
    have a := (G.exactPair nu hi).mp l
    exact ⟨Or.inl rfl,⟨n,n,Or.inl (G.sym e)⟩,⟨ni,ni,Or.inl ((a i hi).mpr (Or.inl rfl))⟩,
      ⟨nn,nn,Or.inl ((a _ (G.step hi)).mpr (Or.inr rfl))⟩⟩
  have ni : x≠i := fun g => nx (g.symm ▸ hi)
  have nn : x≠G.nxt i := fun g => nx (g.symm ▸ G.step hi)
  generalize G.caught V i x = s at *
  match s with
  | [] | [_] | [_,_] => simp
  | a::b::c::r =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact False.elim (small x i _ ni nn (G.move hi).symm (a,a) (b,b) (c,c)
      (valid a (by simp)) (valid b (by simp)) (valid c (by simp))
      (by simp [apart,nd.1.1]) (by simp [apart,nd.1.2.1])
      (by simp [apart,nd.2.1.1]))

theorem links.disjointClass (l : G.links V i j x y) (ne : i≠j) : x≠y := by
  intro e
  have a := (memPick.mp l.1).2.2
  have b := (memPick.mp l.2.1).2.2
  exact ne (a.symm.trans ((congrArg G.label e).trans b))

theorem thirdHub (hi : i∈G.U) (hj : j∈G.U) (ne : i≠j) (l : G.links V i j x y) :
    ∃ u∈G.U, i≠u ∧ G.nxt i≠u ∧ (u=j ∨ u=G.nxt j) := by
  by_cases e : G.nxt i=j
  · refine ⟨G.nxt j,G.step hj,?_,?_,Or.inr rfl⟩
    · intro f
      obtain ⟨_,u,g⟩ := memPick.mp l.2.1
      have a := (G.exactPair u hj).mp g
      have q : G.label y=i := by
        apply (G.exactPair u hi).mpr
        intro z hz
        rw [a z hz]
        omega
      omega
    · have m := G.move hj
      omega
  · exact ⟨j,hj,ne,e,Or.inl rfl⟩

theorem linkFork (hi : i∈G.U) (hj : j∈G.U) {u : Nat} (hu : u∈G.U)
    (pair : u=j ∨ u=G.nxt j) (l : G.links V i j x y) : G.fork i (G.nxt i) u (x,y) := by
  obtain ⟨_,xn,xl⟩ := memPick.mp l.1
  obtain ⟨_,yn,yl⟩ := memPick.mp l.2.1
  have nx : ∀ v∈G.U, x≠v := fun v h e => xn (e.symm ▸ h)
  have ny : ∀ v∈G.U, y≠v := fun v h e => yn (e.symm ▸ h)
  have a := (G.exactPair xn hi).mp xl
  have b := (G.exactPair yn hj).mp yl
  exact ⟨Or.inr l.2.2,
    ⟨nx _ hi,ny _ hi,Or.inl ((a i hi).mpr (Or.inl rfl))⟩,
    ⟨nx _ (G.step hi),ny _ (G.step hi),Or.inl ((a _ (G.step hi)).mpr (Or.inr rfl))⟩,
    ⟨nx _ hu,ny _ hu,Or.inr ((b _ hu).mpr pair)⟩⟩

theorem apartLinks {a b : Nat} (ne : i≠j) (l : G.links V i j x y)
    (m : G.links V i j a b) (xa : x≠a) (yb : y≠b) : apart (x,y) (a,b) := by
  have xi := (memPick.mp l.1).2.2
  have yj := (memPick.mp l.2.1).2.2
  have ai := (memPick.mp m.1).2.2
  have bj := (memPick.mp m.2.1).2.2
  exact ⟨xa,fun e => ne (xi.symm.trans ((congrArg G.label e).trans bj)),
    fun e => ne (ai.symm.trans ((congrArg G.label e.symm).trans yj)),yb⟩

theorem noShortMinor.noThree (small : G.noShortMinor) (hi : i∈G.U) (hj : j∈G.U)
    (ne : i≠j) {a b c d : Nat} (l : G.links V i j x y) (f : G.links V i j a b)
    (g : G.links V i j c d) (xa : x≠a) (yb : y≠b) (xc : x≠c)
    (yd : y≠d) (ac : a≠c) (bd : b≠d) : False := by
  obtain ⟨u,hu,f1,f2,p⟩ := thirdHub hi hj ne l
  exact small i _ _ (G.move hi).symm f1 f2 _ _ _
    (linkFork hi hj hu p l) (linkFork hi hj hu p f) (linkFork hi hj hu p g)
    (apartLinks ne l f xa yb) (apartLinks ne l g xc yd) (apartLinks ne f g ac bd)

theorem noShortMinor.sources (small : G.noShortMinor) (d : V.Nodup)
    (hi : i∈G.U) (hj : j∈G.U) : (G.starts V i j).length ≤ 6 := by
  have nd : (G.starts V i j).Nodup := ndPick _ (ndPick _ d)
  by_cases z : 0 < (G.starts V i j).length
  · obtain ⟨x,xi,ne,y,yj,e⟩ := memberPick z
    have l : G.links V i j x y := ⟨xi,yj,e⟩
    have ly := small.perClass d hi (memPick.mp yj).2.1
    by_cases two : ∃ a b, G.links V i j a b ∧ x≠a ∧ y≠b
    · obtain ⟨a,b,f,xa,yb⟩ := two
      have lb := small.perClass d hi (memPick.mp f.2.1).2.1
      have sub : G.starts V i j ⊆ x::a::(G.caught V i y ++ G.caught V i b) := by
        intro v hv
        obtain ⟨vi,_,w,wj,q⟩ := memPick.mp hv
        simp only [List.mem_cons,List.mem_append]
        by_cases xv : x=v
        · exact Or.inl xv.symm
        by_cases av : a=v
        · exact Or.inr (Or.inl av.symm)
        by_cases yw : y=w
        · subst w
          exact Or.inr (Or.inr (Or.inl (memPick.mpr ⟨vi,G.sym q⟩)))
        by_cases bw : b=w
        · subst w
          exact Or.inr (Or.inr (Or.inr (memPick.mpr ⟨vi,G.sym q⟩)))
        exact False.elim (small.noThree hi hj ne l f ⟨vi,wj,q⟩ xa yb xv yw av bw)
      have g := nd.length_le_of_subset sub
      rw [List.length_cons,List.length_cons,List.length_append] at g
      omega
    · have sub : G.starts V i j ⊆ x::G.caught V i y := by
        intro v hv
        obtain ⟨vi,_,w,wj,q⟩ := memPick.mp hv
        by_cases xv : x=v
        · exact List.mem_cons.mpr (Or.inl xv.symm)
        by_cases yw : y=w
        · subst w
          exact List.mem_cons.mpr (Or.inr (memPick.mpr ⟨vi,G.sym q⟩))
        exact False.elim (two ⟨v,w,⟨vi,wj,q⟩,xv,yw⟩)
      have g := nd.length_le_of_subset sub
      rw [List.length_cons] at g
      omega
  · omega
end
end Even.Core
