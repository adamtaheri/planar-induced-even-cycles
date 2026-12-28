import Threshold
import Forests
/- A graph on a duplicate-free list of vertex identifiers. Its induced cycles
are counted by filtering a powerset, independent of the order of its vertices. -/
namespace Even
open Classical
noncomputable section

def powers : List Nat → List (List Nat)
  | [] => [[]]
  | x::V => powers V ++ (powers V).map (x :: ·)

theorem powerSub {C V : List Nat} (h : C ∈ powers V) : C ⊆ V := by
  induction V generalizing C with
  | nil =>
    have e : C=[] := by simpa [powers] using h
    rw [e]
    exact fun _ j => j
  | cons x V ih =>
    rcases List.mem_append.mp h with a|b
    · exact fun _ e => List.mem_cons_of_mem _ (ih a e)
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp b
    intro v hv
    rcases List.mem_cons.mp hv with e|e
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem _ (ih hs e)

theorem powerPick (V : List Nat) (p : Nat → Prop) : pick V p ∈ powers V := by
  induction V with
  | nil => simp [powers,pick]
  | cons x V ih =>
    by_cases e : p x
    · have q : pick (x::V) p = x :: pick V p := by simp [pick,e]
      rw [q]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · have q : pick (x::V) p = pick V p := by simp [pick,e]
      rw [q]
      exact List.mem_append_left _ ih

theorem powerNd {V : List Nat} (d : V.Nodup) : (powers V).Nodup := by
  induction V with
  | nil => simp [powers]
  | cons x V ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp d
    have j := ih nd
    rw [powers,List.nodup_append]
    refine ⟨j,ndMap j (fun _ _ _ _ e => (List.cons.inj e).2),?_⟩
    intro a ha b hb e
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact nx (powerSub ha (by rw [e]; simp))

theorem powerSupports {V : List Nat} (d : V.Nodup) : distinctSets (powers V) := by
  have recover : ∀ C ∈ powers V, pick V (supp C) = C := by
    induction V with
    | nil =>
      intro C hc
      have e : C=[] := by simpa [powers] using hc
      rw [e]; rfl
    | cons x V ih =>
      intro C hc
      obtain ⟨nx,nd⟩ := List.nodup_cons.mp d
      rcases List.mem_append.mp hc with a|b
      · have e : ¬supp C x := fun h => nx (powerSub a h)
        have eq : pick (x::V) (supp C) = pick V (supp C) := by simp [pick,e]
        exact eq.trans (ih nd C a)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp b
      have eq : pick V (supp (x::t)) = pick V (supp t) := by
        apply List.filter_congr
        intro y hy
        have ne : y≠x := fun e => nx (e ▸ hy)
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        simp [supp,ne]
      have j : supp (x::t) x := by simp [supp]
      have h : pick (x::V) (supp (x::t)) = x::pick V (supp (x::t)) := by simp [pick,j]
      rw [h,eq,ih nd t ht]
  apply ndMap (powerNd d)
  intro C hc D hd e
  rw [←recover C hc,e,recover D hd]

structure Host where
  V : List Nat
  nd : V.Nodup
  adj : Nat → Nat → Prop
  sym : ∀ {x y}, adj x y → adj y x
  ir : ∀ {x}, ¬adj x x
  closed : ∀ x y, adj x y → x∈V

namespace Host
variable (H : Host) (k : Nat)
/-- A connected induced two-regular set of 2k vertices. -/
structure cycle (C : List Nat) : Prop where
  nd : C.Nodup
  len : C.length = 2*k
  two : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧
    ∀ v ∈ C, H.adj x v ↔ v = y ∨ v = z
  connected : ∀ p : Nat → Prop, (∃ x ∈ C, p x) →
    (∀ x ∈ C, p x → ∀ y ∈ C, H.adj x y → p y) → ∀ y ∈ C, p y

def walk : List Nat → Prop
  | [] => True
  | [_] => True
  | x::y::P => H.adj x y ∧ walk (y::P)

variable {H k} {C P : List Nat}

/-- Read pairs off an even path. -/
theorem pairWalk (route : H.walk P) (len : P.length=2*k) :
    ∃ m : List Edge, P=ends m ∧ ∀ e ∈ m, H.adj e.1 e.2 := by
  induction k generalizing P with
  | zero =>
    exact ⟨[],List.length_eq_zero_iff.mp (by omega),by simp⟩
  | succ k ih =>
    match P with
    | [] | [_] => simp at len <;> omega
    | x::y::T =>
      have rest : H.walk T := by
        cases T with
        | nil => exact True.intro
        | cons a t => exact route.2.2
      obtain ⟨m,e,h⟩ := ih rest (by simp only [List.length_cons] at len; omega)
      refine ⟨(x,y)::m,by simp [ends,e],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|z
      · exact route.1
      · exact h u z

namespace cycle
variable (c : H.cycle k C)
include c

theorem saturated {x y z t : Nat} (hx : x∈C) (hy : y∈C) (hz : z∈C)
    (ne : y≠z) (xy : H.adj x y) (xz : H.adj x z) (ht : t∈C)
    (e : H.adj x t) : t=y ∨ t=z := by
  obtain ⟨a,_,b,_,_,h⟩ := c.two x hx
  have s := (h y hy).mp xy
  have v := (h z hz).mp xz
  have u := (h t ht).mp e
  omega

theorem other {x : Nat} (hx : x∈C) (y : Nat) : ∃ z∈C, H.adj x z ∧ z≠y := by
  obtain ⟨a,h,b,t,ne,m⟩ := c.two x hx
  by_cases e : a=y
  · exact ⟨b,t,(m b t).mpr (Or.inr rfl),e ▸ ne.symm⟩
  · exact ⟨a,h,(m a h).mpr (Or.inl rfl),e⟩

/-- Extend a path backwards from the fixed end r. The last two hypotheses
say that all internal vertices of the present path and of its tail are
saturated. At the first repetition we must have closed at r, so connectivity
forces this path to visit all vertices. -/
theorem span {P : List Nat} (r : Nat) (fuel : Nat) {x y : Nat} (sub : x::y::P ⊆ C)
    (d : (x::y::P).Nodup) (route : H.walk (x::y::P))
    (length : C.length≤(x::y::P).length+fuel)
    (tail : r∈y::P)
    (first : r=y ∨ ∃ v∈y::P, H.adj r v)
    (sat : ∀ u∈y::P, u≠r → ∀ v∈C, H.adj u v → v∈x::y::P)
    (sat' : ∀ u∈P, u≠r → ∀ v∈C, H.adj u v → v∈y::P) :
    ∃ Q, C.Perm Q ∧ H.walk Q := by
  have xc : x∈C := sub (by simp)
  have yc : y∈C := sub (by simp)
  have nx := (List.nodup_cons.mp d).1
  have xy : H.adj x y := route.1
  obtain ⟨z,zc,xz,zy⟩ := c.other xc y
  by_cases old : z∈x::y::P
  · have zx : z≠x := fun e => H.ir (e ▸ xz)
    have zp := (List.mem_cons.mp ((List.mem_cons.mp old).resolve_left zx)).resolve_left zy
    have e : z=r := by
      by_cases eq : z=r
      · exact eq
      · exact False.elim (nx (sat' z zp eq x xc (H.sym xz)))
    subst z
    obtain ⟨w,wp,rw⟩ := first.resolve_left zy
    have wc := sub (List.mem_cons_of_mem _ wp)
    have wx : w≠x := fun e => nx (e ▸ wp)
    have back : C ⊆ x::y::P := by
      apply c.connected (fun t => t∈x::y::P) ⟨x,xc,by simp⟩
      intro u hu up v hv uv
      rcases List.mem_cons.mp up with rfl|j
      · rcases c.saturated xc yc zc zy.symm xy xz hv uv with a|a
        · exact a.symm ▸ (by simp)
        · exact a.symm ▸ old
      by_cases eq : u=r
      · subst u
        rcases c.saturated zc wc xc wx rw (H.sym xz) hv uv with a|a
        · exact a.symm ▸ List.mem_cons_of_mem _ wp
        · exact a.symm ▸ (by simp)
      · exact sat u j eq v hv uv
    exact ⟨_,(List.perm_ext_iff_of_nodup c.nd d).mpr (fun _ => ⟨fun h => back h,fun h => sub h⟩),route⟩
  · have low := missLength d sub zc old
    cases fuel with
    | zero => omega
    | succ t =>
      have sub' : z::x::y::P ⊆ C :=
        fun {_} h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ zc) (fun h => sub h)
      refine span r t sub' (List.nodup_cons.mpr ⟨old,d⟩) ⟨H.sym xz,route⟩
        (by simp only [List.length_cons] at length ⊢; omega) (List.mem_cons_of_mem _ tail) ?_ ?_ sat
      · right
        rcases first with j|⟨v,hv,ev⟩
        · subst r
          exact ⟨x,by simp,H.sym xy⟩
        · exact ⟨v,List.mem_cons_of_mem _ hv,ev⟩
      · intro u up ur v vc uv
        rcases List.mem_cons.mp up with rfl|h
        · rcases c.saturated xc zc yc zy xz xy vc uv with a|a
          · exact a.symm ▸ (by simp)
          · exact a.symm ▸ (by simp)
        · exact List.mem_cons_of_mem _ (sat u h ur v vc uv)
termination_by fuel

theorem pairing : ∃ m : List Edge, C.Perm (ends m) ∧ ∀ e ∈ m, H.adj e.1 e.2 := by
  cases C with
  | nil => exact ⟨[],List.Perm.refl _,by simp⟩
  | cons y T =>
    obtain ⟨x,xc,e,n⟩ := c.other (x:=y) (by simp) y
    have sub : [x,y] ⊆ y::T := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|j
      · exact xc
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp j))
    obtain ⟨Q,perm,walk⟩ := c.span y (y::T).length sub (by simp [n])
      ⟨H.sym e,True.intro⟩ (by omega) (by simp) (Or.inl rfl) (by simp) (by simp)
    obtain ⟨m,j,p⟩ := pairWalk walk (perm.length_eq.symm.trans c.len)
    exact ⟨m,perm.trans (List.Perm.of_eq j),p⟩

end cycle
end Host
end
end Even

