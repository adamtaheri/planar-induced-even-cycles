import Tour

/- Exact loss sets of one and two cross edges in the transversal grid. -/
namespace Even
open Classical
noncomputable section

theorem extList {s t : List Nat} (d : s.Nodup) (sub : s ⊆ t) :
    ∃ r, t.Perm (s++r) := by
  induction s generalizing t with
  | nil => exact ⟨t,List.Perm.refl _⟩
  | cons a s ih =>
    have h := sub (show a∈a::s by simp)
    have j : s ⊆ t.erase a := by
      intro x hx
      have ne : x≠a := fun e => (List.nodup_cons.mp d).1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hx]))
    obtain ⟨r,g⟩ := ih (List.nodup_cons.mp d).2 j
    exact ⟨r,(List.perm_cons_erase h).trans (g.cons a)⟩

theorem allOnes {s : List Nat} {f : Nat → Nat} (e : ∀ i ∈ s, f i = 1) :
    (s.map f).prod = 1 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have g := ih (fun i h => e i (by simp [h]))
    rw [List.map_cons,List.prod_cons,g,e a (by simp),Nat.mul_one]

theorem prodAppend (s t : List Nat) : (s++t).prod = s.prod*t.prod := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih,Nat.mul_assoc]

theorem prodBound {s : List Nat} {n : Nat} (h : ∀ x ∈ s, x ≤ n) :
    s.prod ≤ n^s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem prodFloor {s : List Nat} {n : Nat} (h : ∀ x ∈ s, n ≤ x) :
    n^s.length ≤ s.prod := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun u hu => h u (by simp [hu])))

namespace Core
variable {G : Core} {V X L : List Nat}
def fixed (G : Core) (L : List Nat) (x : Nat) := ∀ y ∈ L, G.label x=G.label y → x=y
def restricted (G : Core) (V L : List Nat) (i : Nat) := pick (G.cell V i) (G.fixed L)
def loss (G : Core) (V L : List Nat) := (pick (G.rows V) (fun X => L ⊆ X)).length

theorem rowFixed (r : X ∈ G.rows V) (pins : ∀ y ∈ L, y ∈ V ∧ G.classed y) :
    L ⊆ X ↔ ∀ x ∈ X, G.fixed L x := by
  constructor
  · exact fun s _ hx _ hy e => uniqueInRow r hx (s hy) e
  · intro h y hy
    obtain ⟨x,hx,l⟩ := rowVertex r (pins y hy).2.2
    exact (h x hx y hy l) ▸ hx

theorem lossProd (d : V.Nodup) (pins : ∀ y ∈ L, y ∈ V ∧ G.classed y) :
    G.loss V L = (G.U.map (fun i => (G.restricted V L i).length)).prod := by
  have pr : (pick (G.rows V) (fun X => L ⊆ X)).Perm
      (productRows (G.restricted V L) G.U) := by
    have r : (productRows (G.restricted V L) G.U).Nodup :=
      productNd fun _ _ => ndPick _ (ndPick _ d)
    apply (List.perm_ext_iff_of_nodup (ndPick _ (G.rowsNd d)) r).mpr
    intro Y
    unfold restricted rows
    rw [rowFilter,memPick]
    exact and_congr_right fun e => rowFixed e pins
  exact pr.length_eq.trans (productLen _ _)

theorem pinCell (d : V.Nodup) (pins : ∀ y ∈ L, y ∈ V ∧ G.classed y)
    (nd : (L.map G.label).Nodup) {i : Nat} (hi : i ∈ L.map G.label) :
    (G.restricted V L i).length = 1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  have p : (G.restricted V L (G.label a)).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup (ndPick _ (ndPick _ d)) (by simp)).mpr
    intro b
    rw [List.mem_singleton]
    constructor
    · intro h
      obtain ⟨bc,bf⟩ := memPick.mp h
      exact bf a ha (memPick.mp bc).2.2
    · rintro rfl
      obtain ⟨v,c⟩ := pins b ha
      exact memPick.mpr ⟨memPick.mpr ⟨v,c.1,rfl⟩,(mapDistinct nd).2 _ ha⟩
  exact p.length_eq

theorem freeCell {i : Nat} (hi : i ∉ L.map G.label) : G.restricted V L i = G.cell V i := by
  apply List.filter_eq_self.mpr
  intro y hy
  apply decide_eq_true
  intro x hx e
  have j : G.label y=i := (memPick.mp hy).2.2
  exact False.elim (hi (List.mem_map.mpr ⟨x,hx,e.symm.trans j⟩))

theorem lossExact (d : V.Nodup) (pins : ∀ y ∈ L, y ∈ V ∧ G.classed y)
    {J : List Nat} (perm : G.U.Perm (L.map G.label ++ J)) :
    G.loss V L = (J.map (fun i => (G.cell V i).length)).prod := by
  have ds := List.nodup_append.mp (perm.nodup G.nd)
  let f := fun i => (G.restricted V L i).length
  have j : ((L.map G.label).map f).prod = 1 :=
    allOnes fun _ hi => pinCell d pins ds.1 hi
  have h : J.map f = J.map (fun i => (G.cell V i).length) := by
    apply List.map_inj_left.mpr
    intro i hi
    have m : i ∉ L.map G.label := fun g => ds.2.2 i g i hi rfl
    exact congrArg List.length (freeCell (G:=G) (V:=V) m)
  rw [lossProd d pins]
  change (G.U.map f).prod = _
  rw [permProd (perm.map f),List.map_append,prodAppend,j,h,Nat.one_mul]

theorem cellBound (G : Core) (V : List Nat) (i : Nat) :
    (G.cell V i).length ≤ V.length := List.length_filter_le _ _

theorem lossUpper (d : V.Nodup) (pins : ∀ y ∈ L, y ∈ V ∧ G.classed y) :
    G.loss V L ≤ V.length^(G.U.length-L.length) ∨ ¬L.Nodup := by
  by_cases dl : L.Nodup
  · left
    by_cases good : (L.map G.label).Nodup
    · have sub : L.map G.label ⊆ G.U := by
        intro i hi
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
        exact (pins y hy).2.2
      obtain ⟨J,perm⟩ := extList good sub
      have ln := perm.length_eq
      rw [List.length_append,List.length_map] at ln
      rw [lossExact d pins perm]
      have h : ∀ n ∈ J.map (fun i => (G.cell V i).length), n ≤ V.length := by
        intro n hn
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
        exact cellBound _ _ _
      have g := prodBound h
      rw [List.length_map] at g
      rw [show G.U.length-L.length=J.length by omega]
      exact g
    · by_cases pos : 0 < G.loss V L
      · obtain ⟨X,r,s⟩ := memberPick pos
        have nd : (L.map G.label).Nodup :=
          ndMap dl (fun _ hx _ hy => uniqueInRow r (s hx) (s hy))
        exact False.elim (good nd)
      · omega
  · exact Or.inr dl

theorem pairLoss (d : V.Nodup) {a b : Nat} (av : a∈V) (bv : b∈V)
    (e : G.cross a b) : ∃ r,
      (G.sizes V).Perm ((G.cell V (G.label a)).length::(G.cell V (G.label b)).length::r) ∧
      G.loss V [a,b] = r.prod := by
  have p : ∀ y ∈ [a,b], y∈V ∧ G.classed y := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact ⟨av,e.1⟩
    · exact ⟨bv,e.2.1⟩
  have nd : ([a,b].map G.label).Nodup := by simp [e.2.2.2]
  have sub : [a,b].map G.label ⊆ G.U := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact (p _ hy).2.2
  obtain ⟨J,perm⟩ := extList nd sub
  exact ⟨_,perm.map (fun i => (G.cell V i).length),lossExact d p perm⟩

theorem pairLower (d : V.Nodup) {a b m : Nat} (av : a∈V) (bv : b∈V)
    (e : G.cross a b) (low : ∀ n ∈ G.sizes V, m≤n) :
    m^(G.U.length-2) ≤ G.loss V [a,b] := by
  obtain ⟨r,h,hr⟩ := pairLoss d av bv e
  have lb := prodFloor (s:=r) (fun n hn => low n (h.symm.subset (by simp [hn])))
  have len := h.length_eq
  simp only [sizes,List.length_map,List.length_cons] at len
  rw [hr,show G.U.length-2=r.length by omega]
  exact lb
end Core
end
end Even
